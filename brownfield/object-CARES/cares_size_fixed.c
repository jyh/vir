/* Copyright 1998 by the Massachusetts Institute of Technology.
 *
 * Permission to use, copy, modify, and distribute this
 * software and its documentation for any purpose and without
 * fee is hereby granted, provided that the above copyright
 * notice appear in all copies and that both that copyright
 * notice and this permission notice appear in supporting
 * documentation, and that the name of M.I.T. not be used in
 * advertising or publicity pertaining to distribution of the
 * software without specific, written prior permission.
 * M.I.T. makes no representations about the suitability of
 * this software for any purpose.  It is provided "as is"
 * without express or implied warranty.
 */

/* Extracted by extract_cares.py (STATUS-vir row 708) from c-ares ares_create_query.c at cares-1_12_0 (blob 7f4c52d41dfbf45f80addd9611c8665f7e543b73):
 * the FIXED size of the name part, line 105's `strlen(name) + 2` (its HFIXEDSZ, QFIXEDSZ and EDNS terms belong to D1),
 * with strlen as its loop (D5). */
#include <stddef.h>

size_t
cares_size_fixed(const char *name)
{
  size_t n = 0;

  while (name[n])   /* D5 */
    n++;
  return n + 2;
}
