# pg_extjoinsel/Makefile

MODULE_big = pg_extjoinsel
OBJS = \
	$(WIN32RES) \
	ejs_core.o \
	ejs_detour.o \
	pg_extjoinsel.o
PGFILEDESC = "pg_extjoinsel - estimate joins using extended statistics"

REGRESS = pg_extjoinsel

PG_CONFIG ?= pg_config
PGXS := $(shell $(PG_CONFIG) --pgxs)
include $(PGXS)
