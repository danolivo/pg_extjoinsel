# pg_extjoinsel

Estimate joins using extended statistics, on existing PostgreSQL 18
binaries.

PostgreSQL uses extended statistics (`CREATE STATISTICS`) only for
restrictions on a single table. A join on several correlated columns, such
as a composite key or a reference made of a type and an id, is estimated
clause by clause, and the selectivities are multiplied as if the columns
were independent. That often underestimates joins by orders of magnitude.

This module also uses `mcv` statistics for equality join clauses. It is a
port of a proposed core patch, based on Tomas Vondra's work in the
[pgsql-hackers thread "using extended statistics to improve join estimates"](https://postgr.es/m/c8c0ff31-3a8a-7562-bbd3-78b2ec65f16c@enterprisedb.com),
and produces the same estimates as that patch.

> **Experimental, for test systems.** The module rewrites machine code of
> the running server (see [How it hooks in](#how-it-hooks-in)). Do not load
> it into a production system.

## What it estimates

- **Two extended MCVs.** When an `mcv` statistics object on each side of a
  join covers all the equality clauses between the two tables, the two MCV
  lists are combined the way `eqjoinsel` combines per-column MCV lists.
- **Restrictions.** Restrictions on the joined tables covered by the same
  statistics objects are taken into account: the module estimates
  P(join clauses | restrictions), which helps when the restrictions are
  correlated with the join keys. For a single join clause this is the only
  thing the module adds, so a single clause is estimated only when there
  are such restrictions.
- **Extended and per-column MCV.** With a single equality clause, an
  extended MCV on one side can be combined with the per-column MCV on the
  other side, as long as the extended one covers some restrictions.

Details:

- MCV items are grouped by the distinct values of the join keys, so the join
  may use only some of the columns of the statistics object. The part of
  the data not covered by the MCV is estimated from the number of distinct
  join keys (`estimate_num_groups`), so `ndistinct` statistics help:
  create the objects as `(mcv, ndistinct)`. The per-column number of
  distinct values is a floor for it: a multi-column `ndistinct` comes from
  the ANALYZE sample and may be far below an exact per-column `n_distinct`
  set with `ALTER TABLE ... ALTER COLUMN ... SET (n_distinct = ...)`.
  Core `estimate_num_groups` does not apply this floor to columns covered by
  a statistics object.
- Join clauses derived from equivalence classes may reference different
  members of a class depending on how the query is written. The module
  picks the pair of tables with members in most classes, so the estimate
  doesn't depend on that.
- Inner, left and full joins. Semi- and anti-joins are left to the regular
  estimation, including the inner-join selectivity used for their costing.
- With non-leakproof operators, the user must be able to read all rows of
  the columns, as for single-table estimates; otherwise the MCV values could
  leak through the operator.
- Only statistics built for the table's inheritance mode are used.
  Partitionwise child joins use the partitions' own statistics.

## Requirements

- PostgreSQL 18.
- x86-64 Linux. On other platforms the module builds, warns when loaded, and
  does nothing.
- A server binary whose `clauselist_selectivity_ext()` and
  `compute_semi_anti_join_factors()` start with common prologue instructions
  (see below). Builds of GCC and Clang at `-O2` usually do.
- No policy that forbids writable code pages (SELinux `execmod`, systemd
  `MemoryDenyWriteExecute=yes`, hardened kernels).

## Build and use

```bash
make PG_CONFIG=/path/to/pg_config
sudo make PG_CONFIG=/path/to/pg_config install
```

```
# postgresql.conf
shared_preload_libraries = 'pg_extjoinsel'
```

Then create statistics on the join columns of both tables, together with
the columns you filter on:

```sql
CREATE STATISTICS orders_stats (mcv, ndistinct) ON customer_id, region, status FROM orders;
CREATE STATISTICS customers_stats (mcv, ndistinct) ON id, region FROM customers;
ANALYZE orders, customers;
```

`LOAD 'pg_extjoinsel'` also works, for the current session (and its parallel
workers) only.

| GUC | Default | Meaning |
|---|---|---|
| `pg_extjoinsel.enable` | `on` | Estimate joins using extended statistics |

## How it hooks in

The planner has no hook for estimating a list of clauses, and calls inside
the `postgres` executable are bound at link time, so a function of the same
name in a library can't intercept them. Instead, when the library is
loaded:

1. It finds `clauselist_selectivity_ext()` with `dlsym()`; the server exports
   its symbols.
2. It decodes whole instructions at the entry until 14 bytes are covered. It
   understands only common prologue instructions; a RIP-relative operand, a
   branch or anything unknown makes it give up with a WARNING.
3. It copies those instructions to a trampoline, followed by a jump back,
   and overwrites the entry with a jump to its own function.

The detour estimates the join clauses it can and passes the rest of the list
to the original function through the trampoline. The same is done for
`compute_semi_anti_join_factors()`, to keep extended statistics out of
semi-join costing. Loaded through `shared_preload_libraries`, the patch is
made once in the postmaster and inherited by every backend.

Data that depends only on a statistics object (the deserialized MCV list,
the restrictions it covers) and the estimates themselves are cached for the
duration of planning, in a memory context created by a `planner_hook`.

**Never put a breakpoint or a uprobe (gdb, `perf probe`, bpftrace) on the
two patched functions** while the module is loaded: the jump reads its target
address from the patched bytes, and backends would crash. Probe
`ejs_clauselist_detour()` and `ejs_semifactors_detour()` instead.

## Limitations

- The module redirects `clauselist_selectivity_ext()` and cannot coexist with
  another module that redirects it too (such as the clause-list mode of
  [pg_refjoinsel](https://github.com/danolivo/pg_refjoinsel) or
  [pg_clsel_detour](https://github.com/danolivo/pg_clsel_detour)): the second
  one finds the entry patched and does nothing.
- It assumes the server multiplies the selectivities of the remaining clauses,
  as upstream PostgreSQL does. A server that combines join clauses
  differently would combine our estimate with a restarted combination of the
  rest.
- Per-clause estimates used for costing (`approx_tuple_count()`) and for
  parameterized paths still assume independent columns.
- If link-time optimization inlined `compute_semi_anti_join_factors()` into
  its caller, that detour has no effect, and semi-join costing may mix the
  two kinds of estimates.
- Equality operators only (with `eqjoinsel` as their join estimator), each
  side of a clause referencing one table.

## Tests

```bash
make installcheck PG_CONFIG=/path/to/pg_config   # on a server with the module preloaded
```

The cases come from the regression tests of the core patch, and the
estimates match it. PostgreSQL 18's own regression suite passes with the
module preloaded.

## License

PostgreSQL License, see [LICENSE](LICENSE). `ejs_core.c` contains functions
copied from PostgreSQL.
