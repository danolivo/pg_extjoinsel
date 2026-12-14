/*-------------------------------------------------------------------------
 *
 * ejs_detour.h
 *	  Runtime interception of functions of the postgres executable.
 *
 * Copyright (c) 2026, Andrei Lepikhov
 *
 *-------------------------------------------------------------------------
 */
#ifndef EJS_DETOUR_H
#define EJS_DETOUR_H

/*
 * Redirect the exported function 'symbol' to 'detour'.  On success sets
 * *original to an entry that runs the original code (calling the function by
 * its name would land in the detour) and returns true; does nothing if
 * *original is already set.  On failure returns false with a reason and
 * leaves the function alone.
 */
extern bool ejs_detour_install(const char *symbol, void *detour,
							   void **original, const char **reason);

#endif							/* EJS_DETOUR_H */
