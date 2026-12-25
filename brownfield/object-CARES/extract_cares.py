#!/usr/bin/env python3
"""extract_cares.py — STATUS-vir row 708 (SURVEY-S2B-SEVENTH, c-ares CVE-2016-5180): the three narrowed objects, cut from the two
pinned upstream blobs by line number. Each slice is checked against its first and last line before use, and refused otherwise.

usage: python3 -I extract_cares.py DIR      DIR holds the two .upstream blobs; writes cares_count.c, cares_size_fixed.c, cares_encode.c
Refuses (rc 2) on an unpinned blob, and (rc 3) if a slice's first or last line is not the pinned text.

The objects (each keeps M.I.T.'s notice, lines 2-15 of the blob):
  cares_count.c       p1's SIZE: the vulnerable counting loop, cares-1_11_0 :101-113 VERBATIM, as `int cares_count(const char *name)`.
  cares_size_fixed.c  p2's SIZE: cares-1_12_0 :105's `strlen(name) + 2` (the name part of its allocation), as
                      `size_t cares_size_fixed(const char *name)`; D5: strlen is written as its loop.
  cares_encode.c      the WRITER, identical in both versions up to `free (buf)`: cares-1_11_0 :155-192, as
                      `int cares_encode(unsigned char *q0, const char *name)`.
Deviations, each stated where it applies:
  D1  the DNS header, question and EDNS stores and the memset are dropped; q starts at the caller's q0 (was *buf + HFIXEDSZ).
  D2  ares_malloc is replaced by the caller's region; a version's own SIZE is the theorem's sizing hypothesis (SURVEY D2, D3).
  D3  `return ARES_EBADNAME` becomes `return -1`; the success return is the count of bytes written, q - q0 (the fix's buflen
      without the header); the fixed version's `free (buf)` before each early return is gone with the allocation (D2).
  D4  `strcmp(name, ".") == 0` becomes `name[0] == '.' && name[1] == '\\0'` (strcmp of a one-character literal).
  D5  strlen(name) is its loop: `while (name[n]) n++;`.
  D6  MAXLABEL is nameser.h's NS_MAXLABEL, 63 (cares-1_11_0 nameser.h :12, blob a0302fd3). The 255-byte MAXCDNAME checks, the
      vulnerable one on the count before writing and the fixed one on the written length after, are dropped from both; they reject
      long names and are outside this narrowing (names in the census are far shorter).
"""
import hashlib
import pathlib
import sys

PIN = {'cares-1_11_0': 'a34dda7de6de6d3280d7ec5c952fd72b32e96fe2', 'cares-1_12_0': '7f4c52d41dfbf45f80addd9611c8665f7e543b73'}
COUNT = (101, 113, '  len = 1;', '    len++;')
WRITER = (155, 192, '  if (strcmp(name, ".") == 0)', '  *q++ = 0;')
SIZE_FIXED_LINE = (105, '  len = strlen(name) + 2 + HFIXEDSZ + QFIXEDSZ +')


def blob_sha(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def cut(lines, spec, name):
    a, b, first, last = spec
    s = lines[a - 1:b]
    if s[0] != first or s[-1] != last:
        print('extract_cares: REFUSED, %s slice :%d-%d is not the pinned text (%r ... %r)' % (name, a, b, s[0], s[-1]), file=sys.stderr)
        sys.exit(3)
    return s


def main(argv):
    d = pathlib.Path(argv[1])
    src = {}
    for tag, sha in PIN.items():
        data = (d / ('ares_create_query.c.%s.upstream' % tag)).read_bytes()
        if blob_sha(data) != sha:
            print('extract_cares: REFUSED, %s is not blob %s' % (tag, sha), file=sys.stderr)
            return 2
        src[tag] = data.decode('utf-8').split('\n')
    v, f = src['cares-1_11_0'], src['cares-1_12_0']
    notice = v[1:15]
    if not notice[0].startswith('/* Copyright 1998 by the Massachusetts Institute of Technology.') or not notice[-1].endswith('*/'):
        print('extract_cares: REFUSED, the notice is not lines 2-15', file=sys.stderr)
        return 3
    if f[SIZE_FIXED_LINE[0] - 1] != SIZE_FIXED_LINE[1]:
        print('extract_cares: REFUSED, cares-1_12_0 :%d is not the pinned size line' % SIZE_FIXED_LINE[0], file=sys.stderr)
        return 3
    head = '\n'.join(notice) + '\n\n'
    count = cut(v, COUNT, 'count')
    (d / 'cares_count.c').write_text(
        head + '/* Extracted by extract_cares.py (STATUS-vir row 708) from c-ares ares_create_query.c at cares-1_11_0 (blob %s):\n'
        ' * the VULNERABLE size computation, lines %d-%d verbatim (CVE-2016-5180: it under-counts a name ending in an escaped dot). */\n'
        '\nint\ncares_count(const char *name)\n{\n  int len;\n  const char *p;\n\n%s\n  return len;\n}\n'
        % (PIN['cares-1_11_0'], COUNT[0], COUNT[1], '\n'.join(count)), encoding='utf-8')
    (d / 'cares_size_fixed.c').write_text(
        head + '/* Extracted by extract_cares.py (STATUS-vir row 708) from c-ares ares_create_query.c at cares-1_12_0 (blob %s):\n'
        ' * the FIXED size of the name part, line %d\'s `strlen(name) + 2` (its HFIXEDSZ, QFIXEDSZ and EDNS terms belong to D1),\n'
        ' * with strlen as its loop (D5). */\n#include <stddef.h>\n\nsize_t\ncares_size_fixed(const char *name)\n{\n'
        '  size_t n = 0;\n\n  while (name[n])   /* D5 */\n    n++;\n  return n + 2;\n}\n'
        % (PIN['cares-1_12_0'], SIZE_FIXED_LINE[0]), encoding='utf-8')
    w = cut(v, WRITER, 'writer')
    body = '\n'.join(w)
    reps = [('  if (strcmp(name, ".") == 0)', "  if (name[0] == '.' && name[1] == '\\0')   /* D4 */"),
            ('  /* Start writing out the name after the header. */\n  q += HFIXEDSZ;\n', '  /* D1: q starts at the caller\'s q0. */\n'),
            ('        return ARES_EBADNAME;', '        return -1;   /* D3 */'),
            ('        return ARES_EBADNAME;', '        return -1;   /* D3 */'),
            ('if (len > MAXLABEL)', 'if (len > 63)   /* D6: NS_MAXLABEL */')]
    for old, new in reps:
        if old not in body:
            print('extract_cares: REFUSED, %r not found in the writer' % old, file=sys.stderr)
            return 3
        body = body.replace(old, new, 1)
    (d / 'cares_encode.c').write_text(
        head + '/* Extracted by extract_cares.py (STATUS-vir row 708) from c-ares ares_create_query.c at cares-1_11_0 (blob %s):\n'
        ' * the WRITER, lines %d-%d verbatim except D1, D3, D4 and D6 (cares-1_12_0 differs only by `free (buf)` before its two early\n'
        ' * returns, gone with the allocation, D2). Returns the bytes written, or -1 for ARES_EBADNAME. */\n\n'
        'int\ncares_encode(unsigned char *q0, const char *name)\n{\n  int len;\n  unsigned char *q = q0;\n  const char *p;\n\n%s\n\n'
        '  return (int)(q - q0);   /* D3 */\n}\n' % (PIN['cares-1_11_0'], WRITER[0], WRITER[1], body), encoding='utf-8')
    print('wrote cares_count.c, cares_size_fixed.c, cares_encode.c')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
