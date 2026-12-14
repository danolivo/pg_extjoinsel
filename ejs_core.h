/*-------------------------------------------------------------------------
 *
 * ejs_core.h
 *	  Copies of static functions of PostgreSQL 18, see ejs_core.c.
 *
 *-------------------------------------------------------------------------
 */
#ifndef EJS_CORE_H
#define EJS_CORE_H

#include "nodes/pathnodes.h"
#include "statistics/statistics.h"

extern bool ejs_stat_covers_expressions(StatisticExtInfo *stat, List *exprs,
										Bitmapset **expr_idxs);
extern bool ejs_is_compatible_clause(PlannerInfo *root, Node *clause,
									 Index relid, Bitmapset **attnums,
									 List **exprs);
extern int	ejs_mcv_match_expression(Node *expr, Bitmapset *keys, List *exprs,
									 Oid *collid);
extern bool *ejs_mcv_get_match_bitmap(PlannerInfo *root, List *clauses,
									  Bitmapset *keys, List *exprs,
									  MCVList *mcvlist, bool is_or);

#endif							/* EJS_CORE_H */
