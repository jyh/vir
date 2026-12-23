"""STATUS-vir row 834 (PRICE-MUSL-DNEXPAND): the variants T is run on to PRICE the two routes. None is an object of record.
Refuses any blob but the two named (git's blob sha, computed here). Every edit is asserted to apply exactly once.
  - dn_expand_fixed.c      v1.1.2 (blob 849df19a13cf) under D1 only (the `#include "libc.h"` and `weak_alias` lines dropped),
                           the fixed twin of extract_musl.py's dn_expand.c (v1.1.1 under D1).
  - dn_expand{,_fixed}_a.c ROUTE (A): the message passed as `(base, n, off)`; `end = base + n` and `src = base + off` are locals.
  - dn_expand{,_fixed}_a2.c route (A) with the two pointer EQUALITIES written as in-region differences (`p-base==n`,
                           `p+1-base==n`). A STAND-IN for T rule B2 (pointer equality within one region), written only to
                           measure what T says once B2 exists. It is NOT a proposed deviation.
  - dn_expand_fixed_a3.c   dn_expand_fixed_a2.c with the fixed file's ternary `(space > 254 ? 254 : space)` (an `i32` phi at
                           -O0; T reads only `i1` phis, row 516) written as an `if` on a local. A STAND-IN for T rule B3 (an
                           integer phi), to measure what T says once B3 exists. NOT a proposed deviation.
usage: python3 -I variants_834.py <this directory>   (outputs opened 'x')"""
import hashlib
import os
import sys

d = sys.argv[1]
WANT = {'dn_expand.c.v1.1.1.upstream': '96adf37e4a9f3bd54fb29500726db7fbc728d73e',
        'dn_expand.c.v1.1.2.upstream': '849df19a13cf918f356957e60a7bf2f45aa4618e'}


def read(name):
    raw = open(os.path.join(d, name), 'rb').read()
    got = hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest()
    assert got == WANT[name], (name, got)
    return raw.decode('utf-8')


def edit(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


def d1(text):
    text = edit(text, '#include "libc.h"\n', '')
    return edit(text, 'weak_alias(__dn_expand, dn_expand);\n', '')


def route_a(text):
    text = edit(text, 'int __dn_expand(const unsigned char *base, const unsigned char *end, const unsigned char *src, char *dest, int space)',
                'int __dn_expand(const unsigned char *base, int n, int off, char *dest, int space)')
    return edit(text, '\tconst unsigned char *p = src;\n',
                '\tconst unsigned char *end = base + n, *src = base + off;\n\tconst unsigned char *p = src;\n')


def b2_standin(text):
    text = edit(text, 'if (p==end || !*p) return -1;', 'if (p-base==n || !*p) return -1;')
    return edit(text, 'if (p+1==end) return -1;', 'if (p+1-base==n) return -1;')


vul, fix = d1(read('dn_expand.c.v1.1.1.upstream')), d1(read('dn_expand.c.v1.1.2.upstream'))
assert vul == open(os.path.join(d, 'dn_expand.c'), encoding='utf-8').read(), 'dn_expand.c is not v1.1.1 under D1'
out = {'dn_expand_fixed.c': fix,
       'dn_expand_a.c': route_a(vul), 'dn_expand_fixed_a.c': route_a(fix),
       'dn_expand_a2.c': b2_standin(route_a(vul)), 'dn_expand_fixed_a2.c': b2_standin(route_a(fix)),
       'dn_expand_fixed_a3.c': edit(b2_standin(route_a(fix)), '\tchar *dend = dest + (space > 254 ? 254 : space);\n',
                                    '\tint room = space;\n\tif (room > 254) room = 254;\n\tchar *dend = dest + room;\n')}
for name, text in out.items():
    with open(os.path.join(d, name), 'x', encoding='utf-8') as f:
        f.write(text)
print('wrote', ' '.join(sorted(out)))
