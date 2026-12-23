#!/usr/bin/env python3
"""headline_verdict_diff.py — STATUS-vir row 857 (PREDICTIONS-HEADLINE-DN-GROUND G3): compare two harness/headline_apps.py readings
row by row: each table row `layer\\tname\\t…\\tVERDICT` (the last column), keyed by (layer, name). Prints the rows whose verdict
differs, the rows present in one reading only, and the count compared. EXCLUDE names (comma-separated) are left out of the
comparison and listed.

usage: python3 -I tools/headline_verdict_diff.py A.out B.out [EXCLUDE]"""
import sys


def rows(path):
    out = {}
    for ln in open(path, encoding='utf-8').read().splitlines():
        c = ln.split('\t')
        if len(c) == 8 and c[0] != 'layer':
            out[(c[0], c[1])] = c[7]
    return out


def main(argv):
    if len(argv) not in (3, 4):
        print(__doc__)
        return 2
    a, b = rows(argv[1]), rows(argv[2])
    ex = set(argv[3].split(',')) if len(argv) == 4 else set()
    keys = sorted(k for k in set(a) | set(b) if k[1] not in ex)
    only = [k for k in keys if (k in a) != (k in b)]
    diff = [k for k in keys if k in a and k in b and a[k] != b[k]]
    print('rows: A %d, B %d; compared %d (excluded %s)' % (len(a), len(b), len(keys) - len(only), sorted(ex)))
    for k in only:
        print('ONLY IN %s: %s' % ('A' if k in a else 'B', k))
    for k in diff:
        print('DIFFERS: %s: %s -> %s' % (k, a[k], b[k]))
    for k in sorted(k for k in set(a) | set(b) if k[1] in ex):
        print('EXCLUDED: %s: %s -> %s' % (k, a.get(k), b.get(k)))
    print('verdict: %d differ, %d in one reading only' % (len(diff), len(only)))
    return 1 if diff or only else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
