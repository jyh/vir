#!/usr/bin/env python3
"""extract_cares_fixed.py — STATUS-vir row 709 step 1 (ERRATUM E1, ERRATA-CARES.md): p2's OWN writer, from the 1.12.0 blob.

usage: python3 -I extract_cares_fixed.py <dir holding the pinned blobs>   (writes cares_encode_fixed.c beside them)

cares_encode.c (extract_cares.py) is 1.11.0's writer: its counter is `int len` (1.11.0:91). 1.12.0's is `size_t len` (:91).
This script writes cares_encode_fixed.c: 1.12.0's writer, lines 129-170, under the SAME narrowing as extract_cares.py (D1, D3,
D4, D6, taken from it, not retyped), plus D2's other half: 1.12.0's two `free (buf);` lines, before its two early returns, go
with the allocation (their braces stay). Its declarations are 1.12.0's: `size_t len;`, `unsigned char *q = q0;`,
`const char *p;`. It refuses a blob that is not pinned, a slice that is not the pinned text, and a `free` count other than 2.
"""
import importlib.util
import pathlib
import sys

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('extract_cares', here / 'extract_cares.py')
E = importlib.util.module_from_spec(spec)
spec.loader.exec_module(E)

WRITER_FIXED = (129, 170, '  if (strcmp(name, ".") == 0)', '  *q++ = 0;')
DECL = (91, '  size_t len;')


def main(argv):
    d = pathlib.Path(argv[1])
    data = (d / 'ares_create_query.c.cares-1_12_0.upstream').read_bytes()
    if E.blob_sha(data) != E.PIN['cares-1_12_0']:
        print('extract_cares_fixed: REFUSED, not blob %s' % E.PIN['cares-1_12_0'], file=sys.stderr)
        return 2
    f = data.decode('utf-8').split('\n')
    if f[DECL[0] - 1] != DECL[1]:
        print('extract_cares_fixed: REFUSED, :%d is not %r' % DECL, file=sys.stderr)
        return 3
    notice = f[1:15]
    if not notice[0].startswith('/* Copyright 1998 by the Massachusetts Institute of Technology.') or not notice[-1].endswith('*/'):
        print('extract_cares_fixed: REFUSED, the notice is not lines 2-15', file=sys.stderr)
        return 3
    body = '\n'.join(E.cut(f, WRITER_FIXED, 'writer (1.12.0)'))
    fr = '        free (buf);\n'
    if body.count(fr) != 2:
        print('extract_cares_fixed: REFUSED, %d `free (buf);` lines, not 2' % body.count(fr), file=sys.stderr)
        return 3
    body = body.replace(fr, '')   # D2
    reps = [('  if (strcmp(name, ".") == 0)', "  if (name[0] == '.' && name[1] == '\\0')   /* D4 */"),
            ('  /* Start writing out the name after the header. */\n  q += HFIXEDSZ;\n', '  /* D1: q starts at the caller\'s q0. */\n'),
            ('        return ARES_EBADNAME;', '        return -1;   /* D3 */'),
            ('        return ARES_EBADNAME;', '        return -1;   /* D3 */'),
            ('if (len > MAXLABEL)', 'if (len > 63)   /* D6: NS_MAXLABEL */')]
    for old, new in reps:
        if old not in body:
            print('extract_cares_fixed: REFUSED, %r not found in the writer' % old, file=sys.stderr)
            return 3
        body = body.replace(old, new, 1)
    out = d / 'cares_encode_fixed.c'
    with open(out, 'x', encoding='utf-8') as fh:
        fh.write('\n'.join(notice) + '\n\n'
                 '/* Extracted by extract_cares_fixed.py (STATUS-vir row 709, ERRATUM E1) from c-ares ares_create_query.c at cares-1_12_0\n'
                 ' * (blob %s): the FIXED version\'s WRITER, lines %d-%d verbatim except D1, D3, D4 and D6 (extract_cares.py\'s\n'
                 ' * replacements) and D2 (its two `free (buf);` lines). Its counter is 1.12.0\'s `size_t len` (:%d). Returns the bytes\n'
                 ' * written, or -1 for ARES_EBADNAME. */\n#include <stddef.h>\n\n'
                 'int\ncares_encode_fixed(unsigned char *q0, const char *name)\n{\n  size_t len;\n  unsigned char *q = q0;\n'
                 '  const char *p;\n\n%s\n\n  return (int)(q - q0);   /* D3 */\n}\n'
                 % (E.PIN['cares-1_12_0'], WRITER_FIXED[0], WRITER_FIXED[1], DECL[0], body))
    print('wrote cares_encode_fixed.c')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
