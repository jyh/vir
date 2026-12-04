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

/* Extracted by extract_cares.py (STATUS-vir row 708) from c-ares ares_create_query.c at cares-1_11_0 (blob a34dda7de6de6d3280d7ec5c952fd72b32e96fe2):
 * the VULNERABLE size computation, lines 101-113 verbatim (CVE-2016-5180: it under-counts a name ending in an escaped dot). */

int
cares_count(const char *name)
{
  int len;
  const char *p;

  len = 1;
  for (p = name; *p; p++)
    {
      if (*p == '\\' && *(p + 1) != 0)
        p++;
      len++;
    }
  /* If there are n periods in the name, there are n + 1 labels, and
   * thus n + 1 length fields, unless the name is empty or ends with a
   * period.  So add 1 unless name is empty or ends with a period.
   */
  if (*name && *(p - 1) != '.')
    len++;
  return len;
}
