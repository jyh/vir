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
 * the WRITER, lines 155-192 verbatim except D1, D3, D4 and D6 (cares-1_12_0 differs only by `free (buf)` before its two early
 * returns, gone with the allocation, D2). Returns the bytes written, or -1 for ARES_EBADNAME. */

int
cares_encode(unsigned char *q0, const char *name)
{
  int len;
  unsigned char *q = q0;
  const char *p;

  if (name[0] == '.' && name[1] == '\0')   /* D4 */
    name++;

  /* D1: q starts at the caller's q0. */
  while (*name)
    {
      if (*name == '.')
        return -1;   /* D3 */

      /* Count the number of bytes in this label. */
      len = 0;
      for (p = name; *p && *p != '.'; p++)
        {
          if (*p == '\\' && *(p + 1) != 0)
            p++;
          len++;
        }
      if (len > 63)   /* D6: NS_MAXLABEL */
        return -1;   /* D3 */

      /* Encode the length and copy the data. */
      *q++ = (unsigned char)len;
      for (p = name; *p && *p != '.'; p++)
        {
          if (*p == '\\' && *(p + 1) != 0)
            p++;
          *q++ = *p;
        }

      /* Go to the next label and repeat, unless we hit the end. */
      if (!*p)
        break;
      name = p + 1;
    }

  /* Add the zero-length label at the end. */
  *q++ = 0;

  return (int)(q - q0);   /* D3 */
}
