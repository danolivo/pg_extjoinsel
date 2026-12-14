--
-- pg_extjoinsel: estimating joins using extended statistics
--
-- The cases come from the regression tests of the core patch this module is
-- a port of, and the estimates must be the same.
--
LOAD 'pg_extjoinsel';
SHOW pg_extjoinsel.enable;

-- check the number of estimated/actual rows in the top node
-- check the number of estimated/actual rows in the top node
create function check_estimated_rows(text) returns table (estimated int, actual int)
language plpgsql as
$$
declare
    ln text;
    tmp text[];
    first_row bool := true;
begin
    for ln in
        execute format('explain analyze %s', $1)
    loop
        if first_row then
            first_row := false;
            tmp := regexp_match(ln, 'rows=(\d*) .* rows=(\d*)');
            return query select tmp[1]::int, tmp[2]::int;
        end if;
    end loop;
end;
$$;

-- Test join estimates.
CREATE TABLE join_test_1 (a int, b int, c int);
CREATE TABLE join_test_2 (a int, b int, c int);

INSERT INTO join_test_1 SELECT mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,1000) s(i);
INSERT INTO join_test_2 SELECT mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,1000) s(i);

ANALYZE join_test_1;
ANALYZE join_test_2;

SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b))');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 0');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 5 and j2.c < 3');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 5 and j2.c > 5');

-- single join clause, with baserel restrictions
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1)) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1)) where j1.c < 5 and j2.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1)) where j1.c < 5 and j2.c > 5');

SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a + 1) where j1.c < 5');

-- create extended statistics on the join/where columns
CREATE STATISTICS join_stats_1 ON a, b, c, (a+1), (b+1) FROM join_test_1;
CREATE STATISTICS join_stats_2 ON a, b, c, (a+1), (b+1) FROM join_test_2;

ANALYZE join_test_1;
ANALYZE join_test_2;

SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b))');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 0');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 5 and j2.c < 3');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1) and (j1.b = j2.b)) where j1.c < 5 and j2.c > 5');

-- single join clause, with baserel restrictions
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1)) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1)) where j1.c < 5 and j2.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a + 1 = j2.a + 1)) where j1.c < 5 and j2.c > 5');

SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a + 1) where j1.c < 5');

-- try combining with single-column (and single-expression) statistics
DROP STATISTICS join_stats_2;

SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a) where j1.c < 5');

-- no MCV on join_test_2 (on the (a+1) expression)
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a + 1) where j1.c < 5');

CREATE STATISTICS join_stats_2 ON (a+1) FROM join_test_2;
ANALYZE join_test_2;

SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a + 1 = j2.a + 1) where j1.c < 5');

-- system attributes are not supported, fall back to regular estimates
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.ctid = j2.ctid and j1.a = j2.a)');

-- semi-joins are not supported, fall back to regular estimates
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 where exists (select 1 from join_test_2 j2 where j1.a = j2.a and j1.b = j2.b) and j1.c < 5');

-- statistics with different attnums on each side, and join clauses
-- referencing the second relation first
CREATE TABLE join_test_3 (x int, y int, z int, b int, a int, c int);
INSERT INTO join_test_3 SELECT 0, 0, 0, mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_3 (mcv) ON b, a, c FROM join_test_3;
CREATE STATISTICS join_stats_2b (mcv) ON a, b, c FROM join_test_2;
ANALYZE join_test_2, join_test_3;

SELECT * FROM check_estimated_rows('select * from join_test_2 j2 left join join_test_3 j3 on (j3.a = j2.a and j3.b = j2.b) where j2.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_2 j2 join join_test_3 j3 on (j3.a = j2.a and j3.b = j2.b) where j3.c < 5');

-- join clauses between several pairs of relations in one list
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a = j2.a and j1.b = j2.b) join join_test_3 j3 on (j3.a = j1.a and j3.b = j2.b)');

-- the estimate must not depend on which members of the equivalence classes
-- the join clauses reference
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a = j2.a and j1.b = j2.b) join join_test_3 j3 on (j2.a = j3.a and j2.b = j3.b) where j1.c < 5');
SELECT * FROM check_estimated_rows('select * from join_test_3 j3 join join_test_2 j2 on (j3.a = j2.a) join join_test_1 j1 on (j2.a = j1.a and j3.b = j1.b and j2.b = j1.b) where j1.c < 5');

-- OR of ANDed join clauses: their selectivity is set before the relation
-- sizes are known, so extended statistics must stay out of it
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on ((j1.a = j2.a and j1.b = j2.b and j1.c = 1) or (j1.a = j2.b and j1.b = j2.a and j1.c = 2))');

-- full join
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 full join join_test_2 j2 on (j1.a = j2.a and j1.b = j2.b)');

-- genetic query optimizer
SET geqo_threshold = 2;
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a = j2.a and j1.b = j2.b) join join_test_3 j3 on (j2.a = j3.a and j2.b = j3.b) where j1.c < 5');
RESET geqo_threshold;

-- enough MCV groups to match them using a hash table
CREATE TABLE join_test_14 (a int, b int, c int);
INSERT INTO join_test_14 SELECT mod(i,150), mod(i,150), mod(i,10) FROM generate_series(1,3000) s(i);
CREATE STATISTICS join_stats_14 (mcv) ON a, b, c FROM join_test_14;
ALTER STATISTICS join_stats_14 SET STATISTICS 200;
ANALYZE join_test_14;
SELECT * FROM check_estimated_rows('select * from join_test_14 t1 join join_test_14 t2 on (t1.a = t2.a and t1.b = t2.b) where t1.c < 5');
DROP TABLE join_test_14;

-- join estimation using extended statistics can be disabled
SET pg_extjoinsel.enable = off;
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a = j2.a and j1.b = j2.b) join join_test_3 j3 on (j2.a = j3.a and j2.b = j3.b) where j1.c < 5');
RESET pg_extjoinsel.enable;

-- a single join clause without restrictions is left to per-column statistics
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_2 j2 on (j1.a = j2.a)');

-- join clause on the nullable side of a lower outer join
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 left join join_test_2 j2 on (j1.a = j2.a) left join join_test_3 j3 on (j2.a = j3.a and j2.b = j3.b)');

-- the same with expressions
CREATE STATISTICS join_stats_2c (mcv) ON (a+1), (b+1), c FROM join_test_2;
ANALYZE join_test_2;
SELECT * FROM check_estimated_rows('select * from join_test_3 j3 left join join_test_1 j1 on (j3.a = j1.a) left join join_test_2 j2 on (j1.a + 1 = j2.a + 1 and j1.b + 1 = j2.b + 1)');

-- cross-type join operators
CREATE TABLE join_test_7 (a bigint, b bigint, c int);
INSERT INTO join_test_7 SELECT mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_7 (mcv) ON a, b, c FROM join_test_7;
ANALYZE join_test_7;
SELECT * FROM check_estimated_rows('select * from join_test_1 j1 join join_test_7 j7 on (j1.a = j7.a and j1.b = j7.b) where j7.c < 5');

-- statistics must match the inheritance flag of the relation
CREATE TABLE join_test_8 (a int, b int, c int);
INSERT INTO join_test_8 SELECT mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_8 (mcv) ON a, b, c FROM join_test_8;
ANALYZE join_test_8;
CREATE TABLE join_test_8c () INHERITS (join_test_8);
SELECT * FROM check_estimated_rows('select * from join_test_8 j8 join join_test_1 j1 on (j8.a = j1.a and j8.b = j1.b) where j8.c < 5');
SELECT * FROM check_estimated_rows('select * from only join_test_8 j8 join join_test_1 j1 on (j8.a = j1.a and j8.b = j1.b) where j8.c < 5');

CREATE TABLE join_test_9 (a int, b int, c int) PARTITION BY RANGE (c);
CREATE TABLE join_test_9_1 PARTITION OF join_test_9 FOR VALUES FROM (0) TO (5);
CREATE TABLE join_test_9_2 PARTITION OF join_test_9 FOR VALUES FROM (5) TO (10);
INSERT INTO join_test_9 SELECT mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_9 (mcv) ON a, b, c FROM join_test_9;
ANALYZE join_test_9;
SELECT * FROM check_estimated_rows('select * from join_test_9 j9 join join_test_1 j1 on (j9.a = j1.a and j9.b = j1.b) where j9.c < 5');
SELECT * FROM check_estimated_rows('select * from only join_test_9 j9 join join_test_1 j1 on (j9.a = j1.a and j9.b = j1.b)');

-- NULLs in the join keys, and data not covered by the MCV
CREATE TABLE join_test_10 (a int, b int, c int);
INSERT INTO join_test_10 SELECT NULL, NULL, mod(i,10) FROM generate_series(1,900) s(i);
INSERT INTO join_test_10 SELECT mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,100) s(i);
CREATE STATISTICS join_stats_10 (mcv) ON a, b, c FROM join_test_10;
CREATE TABLE join_test_11 (a int, b int, c int);
INSERT INTO join_test_11 SELECT mod(i,5), mod(i,5), mod(i,5) FROM generate_series(1,500) s(i);
INSERT INTO join_test_11 SELECT 1000 + i, 1000 + i, mod(i,5) FROM generate_series(1,500) s(i);
CREATE STATISTICS join_stats_11 (mcv) ON a, b, c FROM join_test_11;
ANALYZE join_test_10, join_test_11;
SELECT * FROM check_estimated_rows('select * from join_test_10 j10 join join_test_11 j11 on (j10.a = j11.a and j10.b = j11.b)');

-- join keys of a container type with a non-hashable element type
CREATE TABLE join_test_12 (a bit(8)[], b int, c int);
INSERT INTO join_test_12 SELECT array[mod(i,15)::bit(8)], mod(i,15), mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_12 (mcv) ON a, b, c FROM join_test_12;
ANALYZE join_test_12;
SELECT * FROM check_estimated_rows('select * from join_test_12 t1 join join_test_12 t2 on (t1.a = t2.a and t1.b = t2.b) where t1.c < 5');

-- partitionwise joins use the statistics of the partitions
CREATE TABLE join_test_13 (a int, b int, c int) PARTITION BY HASH (a);
CREATE TABLE join_test_13_1 PARTITION OF join_test_13 FOR VALUES WITH (MODULUS 2, REMAINDER 0);
CREATE TABLE join_test_13_2 PARTITION OF join_test_13 FOR VALUES WITH (MODULUS 2, REMAINDER 1);
INSERT INTO join_test_13 SELECT mod(i,10), mod(i,10), mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_13 (mcv) ON a, b, c FROM join_test_13;
CREATE STATISTICS join_stats_13_1 (mcv) ON a, b, c FROM join_test_13_1;
CREATE STATISTICS join_stats_13_2 (mcv) ON a, b, c FROM join_test_13_2;
ANALYZE join_test_13;
SET enable_partitionwise_join = on;
SET enable_hashjoin = off;
SET enable_mergejoin = off;
SET max_parallel_workers_per_gather = 0;
EXPLAIN (COSTS OFF) SELECT * FROM join_test_13 t1 JOIN join_test_13 t2 ON (t1.a = t2.a AND t1.b = t2.b) WHERE t1.c < 5;
SELECT * FROM check_estimated_rows('select * from join_test_13 t1 join join_test_13 t2 on (t1.a = t2.a and t1.b = t2.b) where t1.c < 5');
RESET enable_partitionwise_join;
RESET enable_hashjoin;
RESET enable_mergejoin;
RESET max_parallel_workers_per_gather;

DROP TABLE join_test_1;
DROP TABLE join_test_2;
DROP TABLE join_test_3;
DROP TABLE join_test_7;
DROP TABLE join_test_8 CASCADE;
DROP TABLE join_test_9;
DROP TABLE join_test_10;
DROP TABLE join_test_11;
DROP TABLE join_test_12;
DROP TABLE join_test_13;

-- join clauses on collatable types
CREATE TABLE join_test_4 (a text, b text, c int);
CREATE TABLE join_test_5 (a text, b text, c int);
INSERT INTO join_test_4 SELECT mod(i,10)::text, mod(i,10)::text, mod(i,10) FROM generate_series(1,1000) s(i);
INSERT INTO join_test_5 SELECT mod(i,10)::text, mod(i,10)::text, mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_4 (mcv) ON a, b, c FROM join_test_4;
CREATE STATISTICS join_stats_5 (mcv) ON a, b, c FROM join_test_5;
ANALYZE join_test_4, join_test_5;

SELECT * FROM check_estimated_rows('select * from join_test_4 j4 join join_test_5 j5 on (j4.a = j5.a and j4.b = j5.b) where j4.c < 5');

-- extended MCV on one side, per-column MCV on the other
DROP STATISTICS join_stats_5;
SELECT * FROM check_estimated_rows('select * from join_test_4 j4 join join_test_5 j5 on (j4.a = j5.a) where j4.c < 5');

-- binary-compatible join keys (varchar vs. text)
CREATE TABLE join_test_6 (a varchar, b varchar, c int);
INSERT INTO join_test_6 SELECT mod(i,10)::text, mod(i,10)::text, mod(i,10) FROM generate_series(1,1000) s(i);
CREATE STATISTICS join_stats_6 (mcv) ON a, b, c FROM join_test_6;
ANALYZE join_test_6;
SELECT * FROM check_estimated_rows('select * from join_test_4 j4 join join_test_6 j6 on (j4.a = j6.a and j4.b = j6.b) where j6.c < 5');

DROP TABLE join_test_4;
DROP TABLE join_test_5;
DROP TABLE join_test_6;

-- The per-column ndistinct is a floor for the multi-column one: a sample-based
-- multi-column ndistinct may be far below an exact per-column n_distinct.
-- Here the tables are fully sampled, so the override stands in for that.
CREATE TABLE join_nd_1 (t int, r int);
CREATE TABLE join_nd_2 (t int, r int);
INSERT INTO join_nd_1 SELECT mod(i,5) % 3, mod(i,5) FROM generate_series(1,1000) s(i);
INSERT INTO join_nd_1 SELECT (100 + i) % 3, 100 + i FROM generate_series(1,2000) s(i);
INSERT INTO join_nd_2 SELECT * FROM join_nd_1;
CREATE STATISTICS join_nd_1_stats (mcv, ndistinct) ON t, r FROM join_nd_1;
CREATE STATISTICS join_nd_2_stats (mcv, ndistinct) ON t, r FROM join_nd_2;
ANALYZE join_nd_1, join_nd_2;
SELECT * FROM check_estimated_rows('select * from join_nd_1 a join join_nd_2 b on (a.t = b.t and a.r = b.r)');
ALTER TABLE join_nd_1 ALTER COLUMN r SET (n_distinct = -1);
ALTER TABLE join_nd_2 ALTER COLUMN r SET (n_distinct = -1);
ANALYZE join_nd_1, join_nd_2;
SELECT * FROM check_estimated_rows('select * from join_nd_1 a join join_nd_2 b on (a.t = b.t and a.r = b.r)');
DROP TABLE join_nd_1;
DROP TABLE join_nd_2;

-- Join estimates must not leak MCV values through a leaky operator
CREATE TABLE priv_test_tbl (a int, b int);
INSERT INTO priv_test_tbl SELECT mod(i,5), mod(i,10) FROM generate_series(1,100) s(i);
CREATE STATISTICS priv_test_stats (mcv) ON a, b FROM priv_test_tbl;
ANALYZE priv_test_tbl;
ALTER TABLE priv_test_tbl ENABLE ROW LEVEL SECURITY;
CREATE POLICY priv_test_tbl_pol ON priv_test_tbl USING (2 * a < 0);
CREATE USER regress_ejs_user;
GRANT SELECT ON priv_test_tbl TO regress_ejs_user;
GRANT CREATE ON SCHEMA public TO regress_ejs_user;
SET SESSION AUTHORIZATION regress_ejs_user;
CREATE FUNCTION op_leak_eq(int, int) RETURNS bool
    AS 'BEGIN RAISE NOTICE ''op_leak_eq => %, %'', $1, $2; RETURN $1 = $2; END'
    LANGUAGE plpgsql;
CREATE OPERATOR === (procedure = op_leak_eq, leftarg = int, rightarg = int,
                     join = eqjoinsel);
CREATE TABLE priv_test_join (a int, b int);
INSERT INTO priv_test_join SELECT mod(i,5), mod(i,10) FROM generate_series(1,100) s(i);
CREATE STATISTICS (mcv) ON a, b FROM priv_test_join;
ANALYZE priv_test_join;
EXPLAIN (COSTS OFF) SELECT * FROM priv_test_tbl t
  JOIN priv_test_join j ON t.a === j.a AND t.b === j.b; -- Should not leak
EXPLAIN (COSTS OFF) SELECT * FROM priv_test_tbl t
  JOIN priv_test_join j ON t.a === j.a; -- Should not leak
DROP TABLE priv_test_join;
DROP OPERATOR === (int, int);
DROP FUNCTION op_leak_eq(int, int);
RESET SESSION AUTHORIZATION;
REVOKE CREATE ON SCHEMA public FROM regress_ejs_user;
DROP TABLE priv_test_tbl;
DROP USER regress_ejs_user;
