/*-------------------------------------------------------------------------
 *
 * pg_extjoinsel.c
 *	  Estimate joins using extended statistics, on existing binaries.
 *
 * PostgreSQL 18 uses extended statistics (MCV lists) only for restrictions on
 * a single relation.  This module also uses them for equality join clauses:
 * when an MCV statistics object on each side of a join covers all the
 * equality clauses between the two relations, the two MCV lists are combined
 * the same way eqjoinsel_inner combines per-column MCVs, considering the
 * restrictions of the relations covered by the same statistics objects
 * (conditional probability).  A single join clause can also combine an
 * extended MCV on one side with the per-column MCV on the other.
 *
 * The estimation code is a port of a proposed core patch.  As the planner has
 * no hook for estimating a list of clauses, clauselist_selectivity_ext() is
 * intercepted at runtime (see ejs_detour.c): we estimate the join clauses we
 * can, and pass the rest of the list to the original function.
 *
 * Data that depends only on a statistics object and its relation, and the
 * estimates themselves, are cached for the duration of planning, in a memory
 * context created by our planner_hook.
 *
 * Copyright (c) 2026, Andrei Lepikhov
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/stratnum.h"
#include "access/sysattr.h"
#include "catalog/pg_statistic.h"
#include "catalog/pg_statistic_ext.h"
#include "catalog/pg_type.h"
#include "common/hashfn.h"
#include "fmgr.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/planner.h"
#include "port/pg_bitutils.h"
#include "rewrite/rewriteManip.h"
#include "statistics/extended_stats_internal.h"
#include "statistics/statistics.h"
#include "utils/fmgroids.h"
#include "utils/guc.h"
#include "utils/hsearch.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/selfuncs.h"
#include "utils/syscache.h"
#include "utils/typcache.h"

#include "ejs_core.h"
#include "ejs_detour.h"

PG_MODULE_MAGIC_EXT(.name = "pg_extjoinsel",.version = "1.0");

/* GUC */
static bool ejs_enabled = true;

/* the intercepted functions */
typedef Selectivity (*clauselist_fn) (PlannerInfo *root, List *clauses,
									  int varRelid, JoinType jointype,
									  SpecialJoinInfo *sjinfo,
									  bool use_extended_stats);
typedef void (*semifactors_fn) (PlannerInfo *root, RelOptInfo *joinrel,
								RelOptInfo *outerrel, RelOptInfo *innerrel,
								JoinType jointype, SpecialJoinInfo *sjinfo,
								List *restrictlist,
								SemiAntiJoinFactors *semifactors);

static clauselist_fn clauselist_original = NULL;
static semifactors_fn semifactors_original = NULL;
static planner_hook_type prev_planner_hook = NULL;

/* > 0 while inside our estimation, or compute_semi_anti_join_factors() */
static int	ejs_depth = 0;
static int	ejs_semifactors_depth = 0;

/*
 * Data cached per statistics object for join estimation, see
 * statext_join_cache.
 */
typedef struct StatExtJoinCache
{
	StatisticExtInfo *stat;		/* hash key */
	Oid			statOid;		/* to detect a reused pointer */
	int			nrestrictions;	/* number of baserel restrictions seen */
	bool		have_conditions;	/* conditions computed? */
	bool		have_cmatches;	/* cmatches and csel computed? */
	List	   *conditions;		/* covered baserel restrictions */
	MCVList    *mcv;			/* deserialized MCV list, or NULL */
	bool	   *cmatches;		/* MCV items satisfying them, or NULL */
	double		csel;			/* selectivity of the restrictions */
} StatExtJoinCache;

/*
 * Join estimates remembered for the planning.  The same join clauses get
 * estimated for many join relations, and the estimate depends only on the
 * two base relations and the clauses, so we look it up by the relations
 * first, before doing any other work.
 */
typedef struct EjsMemoKey
{
	PlannerInfo *root;
	int			relid1;
	int			relid2;
} EjsMemoKey;

typedef struct EjsMemoItem
{
	List	   *clauses;		/* the join clauses */
	Selectivity sel;			/* the estimate, or -1 if not possible */
} EjsMemoItem;

typedef struct EjsMemo
{
	EjsMemoKey	key;
	List	   *items;			/* EjsMemoItem entries */
} EjsMemo;

/*
 * State of one (possibly nested) planner call.
 */
typedef struct EjsState
{
	struct EjsState *prev;
	MemoryContext cxt;			/* everything below lives here */
	HTAB	   *stats;			/* StatExtJoinCache entries */
	HTAB	   *memo;			/* EjsMemo entries */
} EjsState;

static EjsState *ejs_state = NULL;

/*
 * A pair of joined relations, with the join clauses between them.
 */
typedef struct JoinPairInfo
{
	Bitmapset  *rels;			/* the two joined relations */
	List	   *clauses;		/* join clauses (OpExpr, no RestrictInfo) */
	Bitmapset  *clause_idxs;	/* positions of the clauses in the input list */
} JoinPairInfo;

static int	statext_join_arg_relid(PlannerInfo *root, Node *expr);
static int	statext_join_relids_relid(PlannerInfo *root, Relids relids);
static Node *statext_join_arg_expr(PlannerInfo *root, Node *expr);
static List *statext_determine_join_restrictions(PlannerInfo *root,
												 RelOptInfo *rel,
												 StatisticExtInfo *info);
static bool *mcv_join_restrictions_bitmap(PlannerInfo *root,
										  StatisticExtInfo *stat,
										  MCVList *mcv, List *conditions);
static Selectivity mcv_combine_simple(PlannerInfo *root, RelOptInfo *rel,
									  StatisticExtInfo *stat,
									  AttStatsSlot *sslot, double stanullfrac,
									  double nd, Node *clause);
static Selectivity mcv_combine_extended(PlannerInfo *root, RelOptInfo *rel1,
										RelOptInfo *rel2,
										StatisticExtInfo *stat1,
										StatisticExtInfo *stat2,
										List *clauses);

/*
 * statext_join_cache
 *		Get the per-statistics data used for join estimation.
 *
 * Join selectivity is estimated many times during join search, so we cache
 * what depends only on the statistics object and its relation: the covered
 * baserel restrictions, and with need_mcv also the deserialized MCV list,
 * the items satisfying the restrictions and their selectivity.
 *
 * Callers make sure the size of the relation is already estimated, so its
 * restrictions are final.  We still check their number, to be safe.
 *
 * Everything lives in the planning's memory context, which survives resets
 * of temporary contexts during join search (GEQO).  Only the results are
 * copied there.
 */
static StatExtJoinCache *
statext_join_cache(PlannerInfo *root, RelOptInfo *rel, StatisticExtInfo *stat,
				   bool need_mcv)
{
	StatExtJoinCache *cache;
	MemoryContext cxt = ejs_state->cxt;
	MemoryContext oldcxt;
	int			nrestrictions = list_length(rel->baserestrictinfo);
	bool		found;

	Assert(stat->kind == STATS_EXT_MCV && stat->rel == rel);
	Assert(rel->rows > 0);

	if (ejs_state->stats == NULL)
	{
		HASHCTL		ctl;

		ctl.keysize = sizeof(StatisticExtInfo *);
		ctl.entrysize = sizeof(StatExtJoinCache);
		ctl.hcxt = cxt;
		ejs_state->stats = hash_create("pg_extjoinsel statistics", 32, &ctl,
									   HASH_ELEM | HASH_BLOBS | HASH_CONTEXT);
	}

	cache = hash_search(ejs_state->stats, &stat, HASH_ENTER, &found);
	if (!found || cache->statOid != stat->statOid)
	{
		memset((char *) cache + sizeof(StatisticExtInfo *), 0,
			   sizeof(StatExtJoinCache) - sizeof(StatisticExtInfo *));
		cache->statOid = stat->statOid;
		cache->nrestrictions = nrestrictions;
		cache->csel = 1.0;
	}

	if (cache->nrestrictions != nrestrictions)
	{
		/* restrictions changed, recompute what depends on them */
		list_free(cache->conditions);
		if (cache->cmatches)
			pfree(cache->cmatches);
		cache->conditions = NIL;
		cache->cmatches = NULL;
		cache->csel = 1.0;
		cache->have_conditions = false;
		cache->have_cmatches = false;
		cache->nrestrictions = nrestrictions;
	}

	if (!cache->have_conditions)
	{
		List	   *conditions;

		conditions = statext_determine_join_restrictions(root, rel, stat);

		oldcxt = MemoryContextSwitchTo(cxt);
		cache->conditions = list_copy(conditions);
		MemoryContextSwitchTo(oldcxt);

		list_free(conditions);
		cache->have_conditions = true;
	}

	if (!need_mcv)
		return cache;

	if (cache->mcv == NULL)
	{
		oldcxt = MemoryContextSwitchTo(cxt);
		cache->mcv = statext_mcv_load(stat->statOid, stat->inherit);
		MemoryContextSwitchTo(oldcxt);
	}

	if (!cache->have_cmatches)
	{
		if (cache->conditions != NIL)
		{
			bool	   *cmatches;

			cmatches = mcv_join_restrictions_bitmap(root, stat, cache->mcv,
													cache->conditions);
			cache->cmatches = MemoryContextAlloc(cxt,
												 sizeof(bool) * cache->mcv->nitems);
			memcpy(cache->cmatches, cmatches, sizeof(bool) * cache->mcv->nitems);
			pfree(cmatches);

			cache->csel = clauselist_selectivity(root, cache->conditions,
												 rel->relid, JOIN_INNER, NULL);
		}
		cache->have_cmatches = true;
	}

	return cache;
}

static EjsMemo *
ejs_memo_lookup(PlannerInfo *root, JoinPairInfo *info)
{
	EjsMemoKey	key;
	bool		found;
	EjsMemo    *memo;

	if (ejs_state->memo == NULL)
	{
		HASHCTL		ctl;

		ctl.keysize = sizeof(EjsMemoKey);
		ctl.entrysize = sizeof(EjsMemo);
		ctl.hcxt = ejs_state->cxt;
		ejs_state->memo = hash_create("pg_extjoinsel estimates", 64, &ctl,
									  HASH_ELEM | HASH_BLOBS | HASH_CONTEXT);
	}

	memset(&key, 0, sizeof(key));
	key.root = root;
	key.relid1 = bms_next_member(info->rels, -1);
	key.relid2 = bms_next_member(info->rels, key.relid1);

	memo = hash_search(ejs_state->memo, &key, HASH_ENTER, &found);
	if (!found)
		memo->items = NIL;

	return memo;
}

/*
 * statext_join_arg_relid
 *		Get the relation referenced by one side of a join clause.
 *
 * Outer joins nulling the Vars are ignored, as the statistics describe the
 * relation itself.  Child relations of partitionwise joins are accepted.
 * Returns -1 unless exactly one such relation is referenced.
 */
static int
statext_join_arg_relid(PlannerInfo *root, Node *expr)
{
	return statext_join_relids_relid(root, pull_varnos(root, expr));
}

/*
 * Is the relation a base relation, or a child of one?
 */
static bool
statext_join_rel_ok(PlannerInfo *root, int relid)
{
	RelOptInfo *rel = find_base_rel_noerr(root, relid);

	return (rel != NULL &&
			(rel->reloptkind == RELOPT_BASEREL ||
			 rel->reloptkind == RELOPT_OTHER_MEMBER_REL));
}

/*
 * statext_join_relids_relid
 *		The same as statext_join_arg_relid, for already known relids.
 */
static int
statext_join_relids_relid(PlannerInfo *root, Relids relids)
{
	int			relid;

	if (!bms_get_singleton_member(relids, &relid))
	{
		Relids		baserelids = bms_difference(relids, root->outer_join_rels);
		bool		single = bms_get_singleton_member(baserelids, &relid);

		bms_free(baserelids);
		if (!single)
			return -1;
	}

	if (!statext_join_rel_ok(root, relid))
		return -1;

	return relid;
}

/*
 * statext_join_arg_expr
 *		Prepare one side of a join clause for matching to statistics.
 *
 * Strips binary-compatible relabeling (like examine_opclause_args), and
 * nulling markers of outer joins, which the statistics expressions don't
 * have.
 */
static Node *
statext_join_arg_expr(PlannerInfo *root, Node *expr)
{
	while (IsA(expr, RelabelType))
		expr = (Node *) ((RelabelType *) expr)->arg;

	if (!IsA(expr, Var) && !bms_is_empty(root->outer_join_rels))
		expr = remove_nulling_relids(expr, root->outer_join_rels, NULL);

	return expr;
}

/*
 * statext_determine_join_restrictions
 *		Get baserel restrictions covered by the statistics object.
 *
 * Returns the baserel RestrictInfos compatible with extended statistics and
 * covered by the given statistics object.  When estimating a join, these let
 * us calculate the conditional probability
 *
 *	P(join clauses | baserel restrictions)
 *
 * which should be a better estimate than just P(join clauses).
 */
static List *
statext_determine_join_restrictions(PlannerInfo *root, RelOptInfo *rel,
									StatisticExtInfo *info)
{
	ListCell   *lc;
	List	   *conditions = NIL;

	foreach(lc, rel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
		Bitmapset  *attnums = NULL;
		List	   *exprs = NIL;

		if (!ejs_is_compatible_clause(root, (Node *) rinfo, rel->relid,
										  &attnums, &exprs))
			continue;

		if (!bms_is_subset(attnums, info->keys) ||
			!ejs_stat_covers_expressions(info, exprs, NULL))
			continue;

		conditions = lappend(conditions, rinfo);
	}

	return conditions;
}

/*
 * statext_find_matching_mcv
 *		Search for an MCV statistics object covering all the given attributes
 *		and expressions.
 *
 * We require the statistics object to cover all the join clauses of a pair of
 * relations, which keeps the estimation simple.  Among the candidates, we
 * prefer the one covering more baserel restrictions (allowing conditional
 * probability), and then the smaller one, on the assumption that fewer
 * columns mean the MCV represents a larger fraction of the data.  Only
 * statistics built for the relation's inheritance mode can be loaded.
 */
static StatisticExtInfo *
statext_find_matching_mcv(PlannerInfo *root, RelOptInfo *rel,
						  Bitmapset *attnums, List *exprs)
{
	bool		inh = root->simple_rte_array[rel->relid]->inh;
	ListCell   *l;
	StatisticExtInfo *mcv = NULL;
	int			mcv_nconditions = 0;

	foreach(l, rel->statlist)
	{
		StatisticExtInfo *stat = (StatisticExtInfo *) lfirst(l);
		int			nconditions;

		if (stat->kind != STATS_EXT_MCV || stat->inherit != inh)
			continue;

		if (!bms_is_subset(attnums, stat->keys) ||
			!ejs_stat_covers_expressions(stat, exprs, NULL))
			continue;

		nconditions =
			list_length(statext_join_cache(root, rel, stat, false)->conditions);

		if (mcv == NULL ||
			nconditions > mcv_nconditions ||
			(nconditions == mcv_nconditions &&
			 bms_num_members(stat->keys) + list_length(stat->exprs) <
			 bms_num_members(mcv->keys) + list_length(mcv->exprs)))
		{
			mcv = stat;
			mcv_nconditions = nconditions;
		}
	}

	return mcv;
}

/*
 * statext_rel_has_join_mcv
 *		Quick check whether a relation may have an MCV usable for a join.
 */
static bool
statext_rel_has_join_mcv(PlannerInfo *root, int relid)
{
	RelOptInfo *rel = find_base_rel(root, relid);
	bool		inh = root->simple_rte_array[relid]->inh;
	ListCell   *lc;

	foreach(lc, rel->statlist)
	{
		StatisticExtInfo *stat = (StatisticExtInfo *) lfirst(lc);

		if (stat->kind == STATS_EXT_MCV && stat->inherit == inh)
			return true;
	}

	return false;
}

/*
 * statext_is_supported_join_clause
 *		Check if a join clause may be estimated using extended statistics.
 *
 * Only equality clauses (Expr = Expr) are supported, each side referencing
 * exactly one relation, and different relations on each side.  On success,
 * *relids is set to the two relations.
 *
 * As a cheap pre-check, at least one of the relations must have an MCV.
 */
static bool
statext_is_supported_join_clause(PlannerInfo *root, Node *clause,
								 Bitmapset **relids)
{
	RestrictInfo *rinfo;
	OpExpr	   *opclause;
	int			relid1,
				relid2;
	ListCell   *lc;

	if (!IsA(clause, RestrictInfo))
		return false;

	rinfo = (RestrictInfo *) clause;
	clause = (Node *) rinfo->clause;

	if (rinfo->pseudoconstant || rinfo->num_base_rels != 2 ||
		!is_opclause(clause) || list_length(((OpExpr *) clause)->args) != 2)
		return false;

	opclause = (OpExpr *) clause;

	/* each side references a single relation, different ones */
	relid1 = statext_join_relids_relid(root, rinfo->left_relids);
	relid2 = statext_join_relids_relid(root, rinfo->right_relids);
	if (relid1 < 0 || relid2 < 0 || relid1 == relid2)
		return false;

	if (!statext_rel_has_join_mcv(root, relid1) &&
		!statext_rel_has_join_mcv(root, relid2))
		return false;

	/* no extended statistics on system attributes */
	foreach(lc, opclause->args)
	{
		Node	   *expr = (Node *) lfirst(lc);

		while (IsA(expr, RelabelType))
			expr = (Node *) ((RelabelType *) expr)->arg;

		if (IsA(expr, Var) &&
			!AttrNumberIsForUserDefinedAttr(((Var *) expr)->varattno))
			return false;
	}

	if (get_oprjoin(opclause->opno) != F_EQJOINSEL)
		return false;

	*relids = bms_add_member(bms_make_singleton(relid1), relid2);
	return true;
}

/*
 * statext_build_ec_pair
 *		Build a join pair from the clauses derived from equivalence classes.
 *
 * Join clauses generated from equivalence classes reference some member of
 * the class on each side of the join, picked depending on the order of the
 * members and the join order.  As all the members on one side are known to
 * be equal, we're free to pick any of them.  So we pick a single pair of
 * relations, one on each side, having members in as many of the classes as
 * possible, and build the join clauses from those members.  That makes the
 * estimate independent of how the query was written, and lets one pair of
 * statistics objects cover all the classes.
 *
 * Returns false if there are not at least two classes to combine.  Otherwise
 * fills *pair and sets *taken to the positions of the clauses it replaces.
 */
static bool
statext_build_ec_pair(PlannerInfo *root, List *clauses,
					  SpecialJoinInfo *sjinfo, Bitmapset *estimatedclauses,
					  JoinPairInfo *pair, Bitmapset **taken)
{
	List	   *ecs = NIL;
	List	   *ec_idxs = NIL;
	ListCell   *lc;
	int			best_rel1 = -1,
				best_rel2 = -1,
				best_count = 1;
	int			r1,
				r2;

	/* only plain inner joins, where both sides are the input relations */
	if (sjinfo->jointype != JOIN_INNER || sjinfo->ojrelid != 0)
		return false;

	/* collect the classes, and the positions of their clauses */
	foreach(lc, clauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
		EquivalenceClass *ec;
		ListCell   *lc2;
		int			pos;

		if (!IsA(rinfo, RestrictInfo) ||
			bms_is_member(foreach_current_index(lc), estimatedclauses))
			continue;

		ec = rinfo->parent_ec;
		if (ec == NULL || ec->ec_has_volatile || ec->ec_has_const ||
			ec->ec_opfamilies == NIL)
			continue;

		pos = -1;
		foreach(lc2, ecs)
		{
			if (lfirst(lc2) == ec)
			{
				pos = foreach_current_index(lc2);
				break;
			}
		}
		if (pos < 0)
		{
			ecs = lappend(ecs, ec);
			ec_idxs = lappend(ec_idxs, NULL);
			pos = list_length(ecs) - 1;
		}

		lfirst(list_nth_cell(ec_idxs, pos)) =
			bms_add_member(list_nth(ec_idxs, pos), foreach_current_index(lc));
	}

	if (list_length(ecs) < 2)
		return false;

	/* find the pair of relations with members in the most classes */
	r1 = -1;
	while ((r1 = bms_next_member(sjinfo->min_lefthand, r1)) >= 0)
	{
		if (!statext_join_rel_ok(root, r1) ||
			!statext_rel_has_join_mcv(root, r1))
			continue;

		r2 = -1;
		while ((r2 = bms_next_member(sjinfo->min_righthand, r2)) >= 0)
		{
			int			count = 0;

			if (!statext_join_rel_ok(root, r2) ||
				!statext_rel_has_join_mcv(root, r2))
				continue;

			foreach(lc, ecs)
			{
				EquivalenceClass *ec = (EquivalenceClass *) lfirst(lc);

				if (bms_is_member(r1, ec->ec_relids) &&
					bms_is_member(r2, ec->ec_relids))
					count++;
			}

			if (count > best_count)
			{
				best_rel1 = r1;
				best_rel2 = r2;
				best_count = count;
			}
		}
	}

	if (best_rel1 < 0)
		return false;

	/* build the join clauses from the members of the two relations */
	memset(pair, 0, sizeof(JoinPairInfo));
	*taken = NULL;

	foreach(lc, ecs)
	{
		EquivalenceClass *ec = (EquivalenceClass *) lfirst(lc);
		EquivalenceMember *em1 = NULL,
				   *em2 = NULL;
		Oid			opno = InvalidOid;
		ListCell   *lc2;

		foreach(lc2, ec->ec_members)
		{
			EquivalenceMember *em = (EquivalenceMember *) lfirst(lc2);
			int			relid;

			if (em->em_is_const)
				continue;

			relid = statext_join_relids_relid(root, em->em_relids);
			if (relid == best_rel1 && em1 == NULL)
				em1 = em;
			else if (relid == best_rel2 && em2 == NULL)
				em2 = em;
		}

		if (em1 == NULL || em2 == NULL)
			continue;

		foreach(lc2, ec->ec_opfamilies)
		{
			opno = get_opfamily_member(lfirst_oid(lc2), em1->em_datatype,
									   em2->em_datatype, BTEqualStrategyNumber);
			if (OidIsValid(opno))
				break;
		}

		if (!OidIsValid(opno) || get_oprjoin(opno) != F_EQJOINSEL)
			continue;

		pair->clauses = lappend(pair->clauses,
								make_opclause(opno, BOOLOID, false,
											  copyObject(em1->em_expr),
											  copyObject(em2->em_expr),
											  InvalidOid, ec->ec_collation));
		*taken = bms_add_members(*taken,
								 list_nth(ec_idxs, foreach_current_index(lc)));
	}

	if (list_length(pair->clauses) < 2)
	{
		list_free_deep(pair->clauses);
		bms_free(*taken);
		return false;
	}

	pair->rels = bms_add_member(bms_make_singleton(best_rel1), best_rel2);
	pair->clause_idxs = bms_copy(*taken);

	return true;
}

/*
 * statext_build_join_pairs
 *		Group the supported, not yet estimated, join clauses by the pair of
 *		relations they join.
 *
 * Returns NULL (and *npairs = 0) if there's nothing to estimate.
 */
static JoinPairInfo *
statext_build_join_pairs(PlannerInfo *root, List *clauses,
						 SpecialJoinInfo *sjinfo, Bitmapset *estimatedclauses,
						 int *npairs)
{
	JoinPairInfo *info = NULL;
	JoinPairInfo ecpair;
	Bitmapset  *taken = NULL;
	int			cnt = 0;
	ListCell   *lc;

	/* there can't be more pairs than clauses */
	if (statext_build_ec_pair(root, clauses, sjinfo, estimatedclauses,
							  &ecpair, &taken))
	{
		info = palloc0_array(JoinPairInfo, list_length(clauses));
		info[cnt++] = ecpair;
	}

	foreach(lc, clauses)
	{
		int			listidx = foreach_current_index(lc);
		Bitmapset  *relids;
		int			i;

		if (bms_is_member(listidx, estimatedclauses) ||
			bms_is_member(listidx, taken))
			continue;

		if (!statext_is_supported_join_clause(root, (Node *) lfirst(lc),
											  &relids))
			continue;

		if (info == NULL)
			info = palloc0_array(JoinPairInfo, list_length(clauses));

		for (i = 0; i < cnt; i++)
		{
			if (bms_equal(relids, info[i].rels))
				break;
		}

		if (i == cnt)
			info[cnt++].rels = relids;
		else
			bms_free(relids);

		info[i].clauses = lappend(info[i].clauses,
								  lfirst_node(RestrictInfo, lc)->clause);
		info[i].clause_idxs = bms_add_member(info[i].clause_idxs, listidx);
	}

	bms_free(taken);

	*npairs = cnt;
	return info;
}

/*
 * statext_pick_join_stats
 *		Pick an extended statistics object covering one side (relation index
 *		0 or 1) of the join clauses of a pair.
 *
 * Returns NULL if there's no suitable statistics object, or if the join
 * operators might leak MCV values the user is not allowed to see.
 */
static StatisticExtInfo *
statext_pick_join_stats(PlannerInfo *root, JoinPairInfo *info,
						RelOptInfo *rel)
{
	int			relid = rel->relid;
	ListCell   *lc;
	Bitmapset  *attnums = NULL;
	List	   *exprs = NIL;
	bool		leakproof = true;

	if (!statext_rel_has_join_mcv(root, relid))
		return NULL;

	/* collect attnums of plain Vars and other expressions for this rel */
	foreach(lc, info->clauses)
	{
		OpExpr	   *opclause = lfirst_node(OpExpr, lc);
		ListCell   *lc2;

		if (leakproof)
			leakproof = get_func_leakproof(get_opcode(opclause->opno));

		foreach(lc2, opclause->args)
		{
			Node	   *arg = (Node *) lfirst(lc2);

			if (statext_join_arg_relid(root, arg) != relid)
				continue;

			arg = statext_join_arg_expr(root, arg);

			if (IsA(arg, Var))
			{
				/* rejected by statext_is_supported_join_clause */
				Assert(AttrNumberIsForUserDefinedAttr(((Var *) arg)->varattno));

				attnums = bms_add_member(attnums, ((Var *) arg)->varattno);
			}
			else
				exprs = lappend(exprs, arg);
		}
	}

	/*
	 * Matching the MCV items calls the join operators on the stored values,
	 * so with a non-leakproof operator the user must be allowed to read all
	 * rows of the columns involved.  See statext_is_compatible_clause.  (The
	 * hash and equality functions used to match and group the items are not
	 * checked, same as in eqjoinsel.)
	 */
	if (!leakproof)
	{
		Bitmapset  *cols = NULL;
		int			attnum = -1;

		/* the attnums offset as pull_varattnos does it */
		while ((attnum = bms_next_member(attnums, attnum)) >= 0)
			cols = bms_add_member(cols,
								  attnum - FirstLowInvalidHeapAttributeNumber);
		if (exprs != NIL)
			pull_varattnos((Node *) exprs, relid, &cols);

		if (!all_rows_selectable(root, relid, cols))
			return NULL;
	}

	return statext_find_matching_mcv(root, rel, attnums, exprs);
}

/*
 * join_selectivity_simple_mcv
 *		Estimate a single join clause, using an extended MCV on one side and
 *		a per-column MCV on the other side.
 *
 * Returns false (and leaves *sel alone) if the other side has no usable
 * per-column statistics.
 */
static bool
join_selectivity_simple_mcv(PlannerInfo *root, RelOptInfo *rel,
							StatisticExtInfo *stat, RelOptInfo *other,
							Node *clause, Selectivity *sel)
{
	OpExpr	   *opexpr = castNode(OpExpr, clause);
	Node	   *expr;
	VariableStatData vardata;
	AttStatsSlot sslot;
	bool		have_mcvs = false;
	double		nd;
	bool		isdefault;

	/* the argument referencing the other relation */
	expr = linitial(opexpr->args);
	if (statext_join_arg_relid(root, expr) != other->relid)
		expr = lsecond(opexpr->args);

	examine_variable(root, expr, 0, &vardata);
	nd = get_variable_numdistinct(&vardata, &isdefault);

	memset(&sslot, 0, sizeof(sslot));

	/* same security check as eqjoinsel, and don't mix in a default ndistinct */
	if (!isdefault && HeapTupleIsValid(vardata.statsTuple) &&
		statistic_proc_security_check(&vardata, get_opcode(opexpr->opno)))
		have_mcvs = get_attstatsslot(&sslot, vardata.statsTuple,
									 STATISTIC_KIND_MCV, InvalidOid,
									 ATTSTATSSLOT_VALUES | ATTSTATSSLOT_NUMBERS);

	if (have_mcvs)
	{
		Form_pg_statistic stats;

		stats = (Form_pg_statistic) GETSTRUCT(vardata.statsTuple);
		*sel = mcv_combine_simple(root, rel, stat, &sslot,
								  stats->stanullfrac, nd, clause);
	}

	free_attstatsslot(&sslot);
	ReleaseVariableStats(vardata);

	return have_mcvs;
}

/*
 * statext_join_estimate
 *		Estimate the join clauses of one pair of relations.
 *
 * Returns -1 if there are no suitable statistics.
 */
static Selectivity
statext_join_estimate(PlannerInfo *root, JoinPairInfo *info,
					  RelOptInfo *rel1, RelOptInfo *rel2)
{
	EjsMemo    *memo = ejs_memo_lookup(root, info);
	EjsMemoItem *item;
	StatisticExtInfo *stat1;
	StatisticExtInfo *stat2;
	MemoryContext oldcxt;
	ListCell   *lc;
	Selectivity sel = -1;

	foreach(lc, memo->items)
	{
		item = (EjsMemoItem *) lfirst(lc);

		if (equal(item->clauses, info->clauses))
			return item->sel;
	}

	stat1 = statext_pick_join_stats(root, info, rel1);
	stat2 = statext_pick_join_stats(root, info, rel2);

	/*
	 * A single join clause is only worth it with baserel restrictions covered
	 * by the statistics; otherwise the per-column statistics describe it at
	 * least as well.  With statistics on one side only, we support a single
	 * clause, combined with the per-column statistics on the other side.
	 */
	if (list_length(info->clauses) == 1 &&
		(stat1 == NULL ||
		 statext_join_cache(root, rel1, stat1, false)->conditions == NIL) &&
		(stat2 == NULL ||
		 statext_join_cache(root, rel2, stat2, false)->conditions == NIL))
		sel = -1;
	else if (stat1 && stat2)
		sel = mcv_combine_extended(root, rel1, rel2, stat1, stat2,
								   info->clauses);
	else if (list_length(info->clauses) == 1 && stat1 &&
			 join_selectivity_simple_mcv(root, rel1, stat1, rel2,
										 linitial(info->clauses), &sel))
		 /* sel is set */ ;
	else if (list_length(info->clauses) == 1 && stat2 &&
			 join_selectivity_simple_mcv(root, rel2, stat2, rel1,
										 linitial(info->clauses), &sel))
		 /* sel is set */ ;
	else
		sel = -1;

	oldcxt = MemoryContextSwitchTo(ejs_state->cxt);
	item = palloc_object(EjsMemoItem);
	item->clauses = copyObject(info->clauses);
	item->sel = sel;
	memo->items = lappend(memo->items, item);
	MemoryContextSwitchTo(oldcxt);

	return sel;
}

/*
 * statext_clauselist_join_selectivity
 *		Estimate join clauses using extended statistics.
 *
 * For each pair of joined relations we look for an extended MCV covering the
 * join clauses on each side.  Similarly to eqjoinsel_inner, we then combine
 * either two extended MCVs, or (with a single join clause) an extended MCV
 * with a per-column MCV on the other side.  Estimated clauses are added to
 * *estimatedclauses, the rest is left for the regular estimation.
 *
 * Returns 1.0 quickly when there's nothing to do, so callers don't need to
 * check anything first.
 */
static Selectivity
statext_clauselist_join_selectivity(PlannerInfo *root, List *clauses,
									int varRelid, SpecialJoinInfo *sjinfo,
									Bitmapset **estimatedclauses)
{
	JoinPairInfo *info;
	int			ninfo;
	Selectivity s = 1.0;

	/* evaluated as a restriction clause (see treat_as_join_clause) */
	if (varRelid != 0 || sjinfo == NULL)
		return 1.0;

	/* we mimic eqjoinsel_inner, so semi/anti joins are not supported */
	if (sjinfo->jointype != JOIN_INNER &&
		sjinfo->jointype != JOIN_LEFT &&
		sjinfo->jointype != JOIN_FULL)
		return 1.0;

	info = statext_build_join_pairs(root, clauses, sjinfo, *estimatedclauses,
									&ninfo);

	for (int i = 0; i < ninfo; i++)
	{
		int			relid1 = bms_next_member(info[i].rels, -1);
		int			relid2 = bms_next_member(info[i].rels, relid1);
		RelOptInfo *rel1 = find_base_rel(root, relid1);
		RelOptInfo *rel2 = find_base_rel(root, relid2);
		Selectivity sel;

		/*
		 * Join clauses may get estimated before the sizes of the relations
		 * (e.g. by extract_restriction_or_clauses), when their restrictions
		 * may not be final yet.  Leave those to the regular estimation.
		 */
		if (rel1->rows <= 0 || rel2->rows <= 0)
			continue;

		sel = statext_join_estimate(root, &info[i], rel1, rel2);
		if (sel < 0)
			continue;

		s *= sel;
		*estimatedclauses = bms_add_members(*estimatedclauses,
											info[i].clause_idxs);
	}

	for (int i = 0; i < ninfo; i++)
	{
		bms_free(info[i].rels);
		list_free(info[i].clauses);
		bms_free(info[i].clause_idxs);
	}
	if (info)
		pfree(info);

	return s;
}

/*
 * Join estimation using MCV lists.
 *
 * We combine an extended MCV on one side of the join with an extended or
 * per-column MCV on the other side, the same way eqjoinsel_inner combines two
 * per-column MCVs.  Restrictions on the base relations covered by an extended
 * MCV are considered too, so we estimate the conditional probability
 *
 *	P(join clauses | baserel restrictions on either side)
 *
 * All frequencies of a side are relative to the rows satisfying its baserel
 * restrictions.
 *
 * The join clauses may cover just a subset of the MCV dimensions (say MCV on
 * (a,b,c) and join clauses on (a,b)), so we first group the MCV items by the
 * distinct values of the join keys, summing their frequencies.  The groups
 * then play the role of the values of a per-column MCV.  Unlike there, the
 * join key values of the groups may also appear in the data not covered by
 * the MCV (with other values in "c").  So eqjoinsel_inner's assumption that
 * the distinct values outside the MCV are (nd - nvalues) only holds when the
 * join keys cover all the MCV dimensions; otherwise we use nd, which tends to
 * underestimate a bit, but less than the other way around overestimates.
 */

/*
 * mcv_join_restrictions_bitmap
 *		Mark the MCV items satisfying the baserel restrictions.
 */
static bool *
mcv_join_restrictions_bitmap(PlannerInfo *root, StatisticExtInfo *stat,
							 MCVList *mcv, List *conditions)
{
	return ejs_mcv_get_match_bitmap(root, conditions, stat->keys, stat->exprs,
									mcv, false);
}

/*
 * Number of MCV groups (both sides together) from which we match them using
 * a hash table, if the operators allow it.
 */
#define MCV_JOIN_HASH_THRESHOLD 200

/*
 * The join clauses between two sides of the join.
 */
typedef struct McvJoinClauses
{
	int			nclauses;
	OpExpr	  **opexprs;		/* the clauses */
	FmgrInfo   *eqprocs;		/* equality operator functions */
	bool	   *reverse;		/* side 1 is the operator's right argument */
	int			hashable;		/* -1 unknown, 0 no, 1 yes */
	FmgrInfo   *hashprocs1;		/* hash functions for side 1 */
	FmgrInfo   *hashprocs2;		/* hash functions for side 2 */
} McvJoinClauses;

/*
 * The distinct join key values of one MCV list, with summed frequencies of
 * the items having them.  Items eliminated by baserel restrictions or with a
 * NULL join key (which never matches) are not included.
 */
typedef struct McvJoinKeys
{
	int			ngroups;
	int			nkeys;
	Datum	   *values;			/* ngroups x nkeys join key values */
	double	   *freqs;			/* summed item frequencies */
	double		mcvfreq;		/* sum of all item frequencies */
	double		nullfreq;		/* items with a NULL join key */
	double		survfreq;		/* items satisfying the restrictions */
	bool		exact;			/* the keys cover all MCV dimensions */
} McvJoinKeys;

/*
 * Summary of one side of the join, relative to the restricted relation.
 */
typedef struct McvJoinSide
{
	double		csel;			/* selectivity of the baserel restrictions */
	double		matchfreq;		/* MCV groups matching the other side */
	double		unmatchfreq;	/* other MCV groups */
	double		otherfreq;		/* non-NULL keys not covered by the MCV */
	double		nd;				/* number of distinct join keys */
	int			nvalues;		/* number of MCV groups */
	bool		exact;			/* MCV keys don't appear in other data */
} McvJoinSide;

static void
mcv_join_clauses_init(McvJoinClauses *jc, int nclauses)
{
	jc->nclauses = 0;
	jc->opexprs = palloc_array(OpExpr *, nclauses);
	jc->eqprocs = palloc_array(FmgrInfo, nclauses);
	jc->reverse = palloc_array(bool, nclauses);
	jc->hashable = -1;
	jc->hashprocs1 = NULL;
	jc->hashprocs2 = NULL;
}

static void
mcv_join_clause_add(McvJoinClauses *jc, OpExpr *opexpr, bool reverse)
{
	int			idx = jc->nclauses++;

	jc->opexprs[idx] = opexpr;
	fmgr_info(get_opcode(opexpr->opno), &jc->eqprocs[idx]);
	jc->reverse[idx] = reverse;
}

/*
 * Look up the hash functions of all the join operators, if they have them.
 * Like eqjoinsel, we need the _ext variant to check container types.
 */
static bool
mcv_join_clauses_hashable(McvJoinClauses *jc)
{
	if (jc->hashable >= 0)
		return (jc->hashable == 1);

	jc->hashable = 0;
	jc->hashprocs1 = palloc_array(FmgrInfo, jc->nclauses);
	jc->hashprocs2 = palloc_array(FmgrInfo, jc->nclauses);

	for (int k = 0; k < jc->nclauses; k++)
	{
		OpExpr	   *opexpr = jc->opexprs[k];
		RegProcedure lhs_hash,
					rhs_hash;

		if (!get_op_hash_functions_ext(opexpr->opno,
									   exprType(linitial(opexpr->args)),
									   &lhs_hash, &rhs_hash))
			return false;

		fmgr_info(jc->reverse[k] ? rhs_hash : lhs_hash, &jc->hashprocs1[k]);
		fmgr_info(jc->reverse[k] ? lhs_hash : rhs_hash, &jc->hashprocs2[k]);
	}

	jc->hashable = 1;
	return true;
}

static void
mcv_join_clauses_free(McvJoinClauses *jc)
{
	pfree(jc->opexprs);
	pfree(jc->eqprocs);
	pfree(jc->reverse);
	if (jc->hashprocs1)
	{
		pfree(jc->hashprocs1);
		pfree(jc->hashprocs2);
	}
}

/*
 * Group the items of an extended MCV list by their join keys.
 *
 * indexes[] are the MCV dimensions of the join keys, collations[] the
 * collations to compare them with, cmatches (or NULL) marks the items
 * satisfying the baserel restrictions.  Items with equal keys are combined
 * using the default hash and equality of the key types; if a type lacks
 * them, each item forms its own group, which is correct but slower.  (If the
 * join operator disagrees with the default equality, the groups only affect
 * the counts of distinct values used for the data outside the MCV.)
 */
static void
mcv_join_keys_from_mcv(McvJoinKeys *keys, MCVList *mcv, int *indexes,
					   Oid *collations, int nkeys, bool *cmatches)
{
	TypeCacheEntry **typentries = palloc_array(TypeCacheEntry *, nkeys);
	bool		can_group = true;
	uint32		nbuckets = pg_nextpower2_32(Max(mcv->nitems, 1));
	int		   *buckets = NULL;
	int		   *next = NULL;
	uint32	   *hashes = NULL;

	keys->ngroups = 0;
	keys->nkeys = nkeys;
	keys->values = palloc_array(Datum, mcv->nitems * nkeys);
	keys->freqs = palloc_array(double, mcv->nitems);
	keys->mcvfreq = keys->nullfreq = keys->survfreq = 0.0;

	/* do the keys cover all the dimensions? */
	{
		Bitmapset  *dims = NULL;

		for (int k = 0; k < nkeys; k++)
			dims = bms_add_member(dims, indexes[k]);
		keys->exact = (bms_num_members(dims) == mcv->ndimensions);
		bms_free(dims);
	}

	for (int k = 0; k < nkeys; k++)
	{
		typentries[k] = lookup_type_cache(mcv->types[indexes[k]],
										  TYPECACHE_EQ_OPR_FINFO |
										  TYPECACHE_HASH_PROC_FINFO);
		if (!OidIsValid(typentries[k]->eq_opr_finfo.fn_oid) ||
			!OidIsValid(typentries[k]->hash_proc_finfo.fn_oid))
			can_group = false;
	}

	if (can_group)
	{
		buckets = palloc_array(int, nbuckets);
		next = palloc_array(int, mcv->nitems);
		hashes = palloc_array(uint32, mcv->nitems);
		for (uint32 b = 0; b < nbuckets; b++)
			buckets[b] = -1;
	}

	for (int i = 0; i < mcv->nitems; i++)
	{
		MCVItem    *item = &mcv->items[i];
		bool		has_null = false;
		Datum	   *values;
		uint32		hash = 0;
		int			g = -1;

		keys->mcvfreq += item->frequency;

		for (int k = 0; k < nkeys; k++)
			has_null |= item->isnull[indexes[k]];

		if (has_null)
			keys->nullfreq += item->frequency;

		if (cmatches != NULL && !cmatches[i])
			continue;

		keys->survfreq += item->frequency;

		if (has_null)
			continue;

		/* look for an existing group with the same keys */
		if (can_group)
		{
			for (int k = 0; k < nkeys; k++)
				hash = hash_combine(hash,
									DatumGetUInt32(FunctionCall1Coll(&typentries[k]->hash_proc_finfo,
																	 collations[k],
																	 item->values[indexes[k]])));

			for (g = buckets[hash & (nbuckets - 1)]; g >= 0; g = next[g])
			{
				bool		equal = (hashes[g] == hash);

				for (int k = 0; k < nkeys && equal; k++)
					equal = DatumGetBool(FunctionCall2Coll(&typentries[k]->eq_opr_finfo,
														   collations[k],
														   keys->values[g * nkeys + k],
														   item->values[indexes[k]]));
				if (equal)
					break;
			}
		}

		if (g >= 0)
		{
			keys->freqs[g] += item->frequency;
			continue;
		}

		/* start a new group */
		g = keys->ngroups++;
		values = &keys->values[g * nkeys];
		for (int k = 0; k < nkeys; k++)
			values[k] = item->values[indexes[k]];
		keys->freqs[g] = item->frequency;

		if (can_group)
		{
			hashes[g] = hash;
			next[g] = buckets[hash & (nbuckets - 1)];
			buckets[hash & (nbuckets - 1)] = g;
		}
	}

	pfree(typentries);
	if (can_group)
	{
		pfree(buckets);
		pfree(next);
		pfree(hashes);
	}
}

/*
 * The values of a per-column MCV list (unique and non-NULL) as join keys.
 */
static void
mcv_join_keys_from_sslot(McvJoinKeys *keys, AttStatsSlot *sslot)
{
	keys->ngroups = sslot->nvalues;
	keys->nkeys = 1;
	keys->values = sslot->values;
	keys->freqs = palloc_array(double, sslot->nvalues);
	keys->mcvfreq = keys->nullfreq = 0.0;
	keys->exact = true;

	for (int i = 0; i < sslot->nvalues; i++)
	{
		keys->freqs[i] = sslot->numbers[i];
		keys->mcvfreq += sslot->numbers[i];
	}

	keys->survfreq = keys->mcvfreq;
}

static void
mcv_join_keys_free(McvJoinKeys *keys, bool free_values)
{
	if (free_values)
		pfree(keys->values);
	pfree(keys->freqs);
}

static inline bool
mcv_join_keys_match(McvJoinClauses *jc, Datum *v1, Datum *v2)
{
	for (int k = 0; k < jc->nclauses; k++)
	{
		Oid			collid = jc->opexprs[k]->inputcollid;
		Datum		result;

		/* keep the operator's argument order */
		if (jc->reverse[k])
			result = FunctionCall2Coll(&jc->eqprocs[k], collid, v2[k], v1[k]);
		else
			result = FunctionCall2Coll(&jc->eqprocs[k], collid, v1[k], v2[k]);

		if (!DatumGetBool(result))
			return false;
	}

	return true;
}

static inline uint32
mcv_join_keys_hash(McvJoinClauses *jc, FmgrInfo *hashprocs, Datum *values)
{
	uint32		hash = 0;

	for (int k = 0; k < jc->nclauses; k++)
		hash = hash_combine(hash,
							DatumGetUInt32(FunctionCall1Coll(&hashprocs[k],
															 jc->opexprs[k]->inputcollid,
															 values[k])));

	return hash;
}

/*
 * mcv_join_match
 *		Find matching groups of two MCV lists, set the match flags, and return
 *		the sum of frequency products of the matching pairs.  *nmatches is set
 *		to the number of matching pairs.
 *
 * With many groups and hashable operators, we hash the second list instead
 * of comparing all pairs.
 */
static double
mcv_join_match(McvJoinClauses *jc, McvJoinKeys *keys1, McvJoinKeys *keys2,
			   bool *matches1, bool *matches2, int *nmatches)
{
	double		s = 0.0;

	*nmatches = 0;

	if (keys1->ngroups + keys2->ngroups >= MCV_JOIN_HASH_THRESHOLD &&
		mcv_join_clauses_hashable(jc))
	{
		uint32		nbuckets = pg_nextpower2_32(Max(keys2->ngroups, 1));
		int		   *buckets = palloc_array(int, nbuckets);
		int		   *next = palloc_array(int, Max(keys2->ngroups, 1));
		uint32	   *hashes = palloc_array(uint32, Max(keys2->ngroups, 1));

		for (uint32 b = 0; b < nbuckets; b++)
			buckets[b] = -1;

		for (int j = 0; j < keys2->ngroups; j++)
		{
			uint32		b;

			hashes[j] = mcv_join_keys_hash(jc, jc->hashprocs2,
										   &keys2->values[j * keys2->nkeys]);
			b = hashes[j] & (nbuckets - 1);
			next[j] = buckets[b];
			buckets[b] = j;
		}

		for (int i = 0; i < keys1->ngroups; i++)
		{
			Datum	   *v1 = &keys1->values[i * keys1->nkeys];
			uint32		hash = mcv_join_keys_hash(jc, jc->hashprocs1, v1);

			for (int j = buckets[hash & (nbuckets - 1)]; j >= 0; j = next[j])
			{
				if (hashes[j] != hash ||
					!mcv_join_keys_match(jc, v1,
										 &keys2->values[j * keys2->nkeys]))
					continue;

				matches1[i] = matches2[j] = true;
				s += keys1->freqs[i] * keys2->freqs[j];
				(*nmatches)++;
			}
		}

		pfree(buckets);
		pfree(next);
		pfree(hashes);
	}
	else
	{
		for (int i = 0; i < keys1->ngroups; i++)
		{
			Datum	   *v1 = &keys1->values[i * keys1->nkeys];

			for (int j = 0; j < keys2->ngroups; j++)
			{
				if (!mcv_join_keys_match(jc, v1,
										 &keys2->values[j * keys2->nkeys]))
					continue;

				matches1[i] = matches2[j] = true;
				s += keys1->freqs[i] * keys2->freqs[j];
				(*nmatches)++;
			}
		}
	}

	return s;
}

/*
 * mcv_join_side
 *		Summarize one side of the join, relative to the restricted relation.
 *
 * csel is the estimated selectivity of the baserel restrictions (1.0 if
 * none), nullfrac the fraction of rows with a NULL join key, nd the number of
 * distinct join keys in the restricted relation.
 */
static void
mcv_join_side(McvJoinSide *side, McvJoinKeys *keys, bool *matches,
			  double csel, double nullfrac, double nd)
{
	double		matched = 0.0,
				unmatched = 0.0,
				nonmcv,
				nonmcv_nulls;

	for (int g = 0; g < keys->ngroups; g++)
	{
		if (matches[g])
			matched += keys->freqs[g];
		else
			unmatched += keys->freqs[g];
	}

	/* the surviving MCV items can't be more than the restricted relation */
	csel = Max(csel, keys->survfreq);
	csel = Max(csel, 1.0e-10);

	/*
	 * The data not covered by the MCV, and the NULLs in it.  NULL keys in the
	 * MCV items are already accounted for.
	 */
	nonmcv = 1.0 - keys->mcvfreq;
	if (nonmcv < 1.0e-10)		/* the MCV covers everything (rounding) */
		nonmcv = 0.0;
	nonmcv_nulls = Min(Max(nullfrac - keys->nullfreq, 0.0), nonmcv);

	side->csel = csel;
	side->matchfreq = matched / csel;
	side->unmatchfreq = unmatched / csel;
	if (nonmcv > 0.0)
		side->otherfreq = (Max(csel - keys->survfreq, 0.0) / csel) *
			(nonmcv - nonmcv_nulls) / nonmcv;
	else
		side->otherfreq = 0.0;
	side->nd = Max(nd, 1.0);
	side->nvalues = keys->ngroups;
	side->exact = keys->exact;

	CLAMP_PROBABILITY(side->matchfreq);
	CLAMP_PROBABILITY(side->unmatchfreq);
	CLAMP_PROBABILITY(side->otherfreq);
}

/*
 * One term of the eqjoinsel_inner formula: the frequency product spread over
 * the distinct values of the other side not accounted for otherwise.
 */
static inline double
mcv_join_term(double freqprod, double nd, int nknown)
{
	if (nd <= nknown)
		return 0.0;

	return freqprod / (nd - nknown);
}

/*
 * mcv_join_selectivity
 *		Combine the matching MCV groups and the two side summaries, the same
 *		way as eqjoinsel_inner.
 *
 * matchprod is the sum of frequency products of matching groups, relative to
 * the unrestricted relations, nmatches the number of matching pairs.
 */
static Selectivity
mcv_join_selectivity(double matchprod, int nmatches,
					 McvJoinSide *side1, McvJoinSide *side2)
{
	double		totalsel1,
				totalsel2;
	Selectivity s;

	matchprod /= (side1->csel * side2->csel);

	totalsel1 = matchprod;
	totalsel1 += mcv_join_term(side1->unmatchfreq * side2->otherfreq,
							   side2->nd, side2->exact ? side2->nvalues : 0);
	totalsel1 += mcv_join_term(side1->otherfreq *
							   (side2->otherfreq + side2->unmatchfreq),
							   side2->nd, side2->exact ? nmatches : 0);

	totalsel2 = matchprod;
	totalsel2 += mcv_join_term(side2->unmatchfreq * side1->otherfreq,
							   side1->nd, side1->exact ? side1->nvalues : 0);
	totalsel2 += mcv_join_term(side2->otherfreq *
							   (side1->otherfreq + side1->unmatchfreq),
							   side1->nd, side1->exact ? nmatches : 0);

	s = Min(totalsel1, totalsel2);
	CLAMP_PROBABILITY(s);

	return s;
}

/*
 * Fraction of rows with a NULL in any of the join keys.  NULLs in correlated
 * columns tend to appear in the same rows, so take the largest fraction
 * rather than assuming independence.
 */
static double
mcv_join_nullfrac(PlannerInfo *root, List *exprs)
{
	double		nullfrac = 0.0;
	ListCell   *lc;

	foreach(lc, exprs)
	{
		VariableStatData vardata;

		examine_variable(root, (Node *) lfirst(lc), 0, &vardata);
		if (HeapTupleIsValid(vardata.statsTuple))
		{
			Form_pg_statistic stats;

			stats = (Form_pg_statistic) GETSTRUCT(vardata.statsTuple);
			nullfrac = Max(nullfrac, stats->stanullfrac);
		}
		ReleaseVariableStats(vardata);
	}

	return nullfrac;
}

/*
 * Number of distinct values of the join keys in a relation of the given size.
 *
 * estimate_num_groups() takes the multi-column ndistinct of the statistics
 * object covering the keys and never looks at the per-column ndistinct of the
 * covered columns.  The multi-column value comes from the ANALYZE sample and
 * is typically far too low for high-cardinality columns, while the per-column
 * value may be exact (n_distinct attribute option).  A combination of columns
 * has at least as many distinct values as any one of them -- the same bound
 * estimate_num_groups() applies to its own clamp -- so use it as a floor.
 * The per-column estimates are scaled to the restricted relation the same way,
 * and that scaling is monotonic, so the floor commutes with it.
 */
static double
mcv_join_ndistinct(PlannerInfo *root, List *exprs, double rows)
{
	double		nd = estimate_num_groups(root, exprs, rows, NULL, NULL);
	ListCell   *lc;

	if (list_length(exprs) < 2)
		return nd;

	foreach(lc, exprs)
	{
		List	   *one = list_make1(lfirst(lc));

		nd = Max(nd, estimate_num_groups(root, one, rows, NULL, NULL));
		list_free(one);
	}

	return nd;
}

/*
 * mcv_combine_extended
 *		Calculate join selectivity by combining two extended MCV lists.
 *
 * The statistics objects cover all the join clauses.
 */
static Selectivity
mcv_combine_extended(PlannerInfo *root, RelOptInfo *rel1, RelOptInfo *rel2,
					 StatisticExtInfo *stat1, StatisticExtInfo *stat2,
					 List *clauses)
{
	int			nclauses = list_length(clauses);
	StatExtJoinCache *cache1 = statext_join_cache(root, rel1, stat1, true);
	StatExtJoinCache *cache2 = statext_join_cache(root, rel2, stat2, true);
	int		   *indexes1 = palloc_array(int, nclauses);
	int		   *indexes2 = palloc_array(int, nclauses);
	Oid		   *collations = palloc_array(Oid, nclauses);
	List	   *exprs1 = NIL,
			   *exprs2 = NIL;
	bool	   *matches1,
			   *matches2;
	McvJoinClauses jc;
	McvJoinKeys keys1,
				keys2;
	McvJoinSide side1,
				side2;
	double		matchprod;
	int			nmatches;
	Selectivity s;
	ListCell   *lc;

	mcv_join_clauses_init(&jc, nclauses);

	/* match each join clause to a dimension of both MCV lists */
	foreach(lc, clauses)
	{
		OpExpr	   *opexpr = lfirst_node(OpExpr, lc);
		int			idx = foreach_current_index(lc);
		Node	   *arg1 = linitial(opexpr->args);
		Node	   *arg2 = lsecond(opexpr->args);
		bool		reverse;

		/* the clause may be either (rel1 op rel2) or (rel2 op rel1) */
		reverse = (statext_join_arg_relid(root, arg1) != rel1->relid);
		if (reverse)
		{
			Node	   *tmp = arg1;

			arg1 = arg2;
			arg2 = tmp;
		}

		Assert(statext_join_arg_relid(root, arg1) == rel1->relid);
		Assert(statext_join_arg_relid(root, arg2) == rel2->relid);

		arg1 = statext_join_arg_expr(root, arg1);
		arg2 = statext_join_arg_expr(root, arg2);

		mcv_join_clause_add(&jc, opexpr, reverse);
		collations[idx] = opexpr->inputcollid;

		indexes1[idx] = ejs_mcv_match_expression(arg1, stat1->keys, stat1->exprs,
											 NULL);
		indexes2[idx] = ejs_mcv_match_expression(arg2, stat2->keys, stat2->exprs,
											 NULL);

		Assert(indexes1[idx] >= 0 && indexes1[idx] < cache1->mcv->ndimensions);
		Assert(indexes2[idx] >= 0 && indexes2[idx] < cache2->mcv->ndimensions);

		exprs1 = lappend(exprs1, arg1);
		exprs2 = lappend(exprs2, arg2);
	}

	mcv_join_keys_from_mcv(&keys1, cache1->mcv, indexes1, collations,
						   nclauses, cache1->cmatches);
	mcv_join_keys_from_mcv(&keys2, cache2->mcv, indexes2, collations,
						   nclauses, cache2->cmatches);

	matches1 = palloc0_array(bool, Max(keys1.ngroups, 1));
	matches2 = palloc0_array(bool, Max(keys2.ngroups, 1));

	matchprod = mcv_join_match(&jc, &keys1, &keys2, matches1, matches2,
							   &nmatches);

	mcv_join_side(&side1, &keys1, matches1, cache1->csel,
				  mcv_join_nullfrac(root, exprs1),
				  mcv_join_ndistinct(root, exprs1, rel1->rows));
	mcv_join_side(&side2, &keys2, matches2, cache2->csel,
				  mcv_join_nullfrac(root, exprs2),
				  mcv_join_ndistinct(root, exprs2, rel2->rows));

	s = mcv_join_selectivity(matchprod, nmatches, &side1, &side2);

	mcv_join_keys_free(&keys1, true);
	mcv_join_keys_free(&keys2, true);
	mcv_join_clauses_free(&jc);
	pfree(matches1);
	pfree(matches2);
	pfree(indexes1);
	pfree(indexes2);
	pfree(collations);
	list_free(exprs1);
	list_free(exprs2);

	return s;
}

/*
 * mcv_combine_simple
 *		Calculate join selectivity by combining an extended MCV list on one
 *		side with a per-column MCV list on the other side.
 *
 * Works like mcv_combine_extended, with a single join clause.  The per-column
 * side has no restrictions considered, just like in eqjoinsel_inner.
 */
static Selectivity
mcv_combine_simple(PlannerInfo *root, RelOptInfo *rel, StatisticExtInfo *stat,
				   AttStatsSlot *sslot, double stanullfrac, double nd,
				   Node *clause)
{
	OpExpr	   *opexpr = castNode(OpExpr, clause);
	StatExtJoinCache *cache = statext_join_cache(root, rel, stat, true);
	Node	   *arg;
	List	   *exprs;
	bool		reverse;
	int			index;
	bool	   *matches1,
			   *matches2;
	McvJoinClauses jc;
	McvJoinKeys keys1,
				keys2;
	McvJoinSide side1,
				side2;
	double		matchprod;
	int			nmatches;
	Selectivity s;

	/* the clause may be either (rel op other) or (other op rel) */
	arg = linitial(opexpr->args);
	reverse = (statext_join_arg_relid(root, arg) != rel->relid);
	if (reverse)
		arg = lsecond(opexpr->args);

	Assert(statext_join_arg_relid(root, arg) == rel->relid);
	arg = statext_join_arg_expr(root, arg);

	mcv_join_clauses_init(&jc, 1);
	mcv_join_clause_add(&jc, opexpr, reverse);

	index = ejs_mcv_match_expression(arg, stat->keys, stat->exprs, NULL);
	Assert(index >= 0 && index < cache->mcv->ndimensions);

	mcv_join_keys_from_mcv(&keys1, cache->mcv, &index, &opexpr->inputcollid,
						   1, cache->cmatches);
	mcv_join_keys_from_sslot(&keys2, sslot);

	matches1 = palloc0_array(bool, Max(keys1.ngroups, 1));
	matches2 = palloc0_array(bool, Max(keys2.ngroups, 1));

	matchprod = mcv_join_match(&jc, &keys1, &keys2, matches1, matches2,
							   &nmatches);

	exprs = list_make1(arg);
	mcv_join_side(&side1, &keys1, matches1, cache->csel,
				  mcv_join_nullfrac(root, exprs),
				  estimate_num_groups(root, exprs, rel->rows, NULL, NULL));
	mcv_join_side(&side2, &keys2, matches2, 1.0, stanullfrac, nd);

	s = mcv_join_selectivity(matchprod, nmatches, &side1, &side2);

	mcv_join_keys_free(&keys1, true);
	mcv_join_keys_free(&keys2, false);
	mcv_join_clauses_free(&jc);
	pfree(matches1);
	pfree(matches2);
	list_free(exprs);

	return s;
}


/*
 * The detour of clauselist_selectivity_ext(): estimate the join clauses we
 * can, and the rest using the original function.
 */
static Selectivity
ejs_clauselist_detour(PlannerInfo *root, List *clauses, int varRelid,
					  JoinType jointype, SpecialJoinInfo *sjinfo,
					  bool use_extended_stats)
{
	Bitmapset  *estimated = NULL;
	List	   *rest = NIL;
	ListCell   *lc;
	Selectivity s;

	/*
	 * Outside planning (no state), inside our own estimation (restrictions
	 * covered by statistics), or for semi-join costing, use the original.
	 */
	if (!ejs_enabled || !use_extended_stats || clauses == NIL ||
		ejs_state == NULL || ejs_depth > 0 || ejs_semifactors_depth > 0)
		return clauselist_original(root, clauses, varRelid, jointype, sjinfo,
								   use_extended_stats);

	ejs_depth++;
	s = statext_clauselist_join_selectivity(root, clauses, varRelid, sjinfo,
											&estimated);
	ejs_depth--;

	if (estimated == NULL)
		return clauselist_original(root, clauses, varRelid, jointype, sjinfo,
								   use_extended_stats);

	foreach(lc, clauses)
	{
		if (!bms_is_member(foreach_current_index(lc), estimated))
			rest = lappend(rest, lfirst(lc));
	}

	if (rest != NIL)
		s *= clauselist_original(root, rest, varRelid, jointype, sjinfo,
								 use_extended_stats);

	list_free(rest);
	bms_free(estimated);

	CLAMP_PROBABILITY(s);
	return s;
}

/*
 * The detour of compute_semi_anti_join_factors().  It divides the inner-join
 * selectivity of the join clauses by the semi-join one, and as we don't
 * estimate semi-joins, we must not estimate the former either.
 */
static void
ejs_semifactors_detour(PlannerInfo *root, RelOptInfo *joinrel,
					   RelOptInfo *outerrel, RelOptInfo *innerrel,
					   JoinType jointype, SpecialJoinInfo *sjinfo,
					   List *restrictlist, SemiAntiJoinFactors *semifactors)
{
	ejs_semifactors_depth++;
	semifactors_original(root, joinrel, outerrel, innerrel, jointype, sjinfo,
						 restrictlist, semifactors);
	ejs_semifactors_depth--;
}

/*
 * planner_hook: the state (and cache) of the planning.
 */
static PlannedStmt *
ejs_planner(Query *parse, const char *query_string, int cursorOptions,
			ParamListInfo boundParams)
{
	EjsState   *state;
	MemoryContext cxt;
	PlannedStmt *result;

	/* at the top level, forget counters left behind by an error */
	if (ejs_state == NULL)
	{
		ejs_depth = 0;
		ejs_semifactors_depth = 0;
	}

	cxt = AllocSetContextCreate(CurrentMemoryContext, "pg_extjoinsel",
								ALLOCSET_DEFAULT_SIZES);
	state = MemoryContextAllocZero(cxt, sizeof(EjsState));
	state->cxt = cxt;
	state->prev = ejs_state;
	ejs_state = state;

	PG_TRY();
	{
		if (prev_planner_hook)
			result = prev_planner_hook(parse, query_string, cursorOptions,
									   boundParams);
		else
			result = standard_planner(parse, query_string, cursorOptions,
									  boundParams);
	}
	PG_FINALLY();
	{
		ejs_state = state->prev;
		MemoryContextDelete(cxt);
	}
	PG_END_TRY();

	return result;
}

void
_PG_init(void)
{
	const char *reason;

	DefineCustomBoolVariable("pg_extjoinsel.enable",
							 "Estimates joins using extended statistics.",
							 NULL,
							 &ejs_enabled,
							 true,
							 PGC_USERSET,
							 GUC_EXPLAIN,
							 NULL, NULL, NULL);
	MarkGUCPrefixReserved("pg_extjoinsel");

	if (!ejs_detour_install("clauselist_selectivity_ext",
							(void *) ejs_clauselist_detour,
							(void **) &clauselist_original, &reason))
	{
		ereport(WARNING,
				(errmsg("pg_extjoinsel cannot intercept clauselist_selectivity_ext(): %s",
						reason),
				 errdetail("Joins are estimated without extended statistics.")));
		return;
	}

	if (!ejs_detour_install("compute_semi_anti_join_factors",
							(void *) ejs_semifactors_detour,
							(void **) &semifactors_original, &reason))
		ereport(WARNING,
				(errmsg("pg_extjoinsel cannot intercept compute_semi_anti_join_factors(): %s",
						reason),
				 errdetail("Semi-join and anti-join costing may mix estimates with and without extended statistics.")));

	prev_planner_hook = planner_hook;
	planner_hook = ejs_planner;
}
