#!/usr/bin/env python3
"""tools/cares_count_rel.py — STATUS-vir row 709 step 6 PRICE (no Lean): how p1's COUNT (cares_count, 1.11.0) and p2's SIZE
(strlen + 2) relate to what the writer writes, |(enc s).1| (the Lean spec, transcribed in cares_enc_check), on cares_native's
population, split by the bug (endsEsc) and by enc's success. Prints a table of the relations, so step 6's statement is read from
the population before any pin.  usage: python3 -I tools/cares_count_rel.py <this tools dir>"""
import collections
import sys
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402
from cares_enc_check import enc  # noqa: E402


def main():
    pop = CN.names()
    tab = collections.Counter()
    worst = {}
    for nm in pop:
        out, ok = enc(nm)
        c = CN.count_p1(nm)
        sz = CN.size_p2(nm)
        bug = CN.ends_esc(nm)
        key = ('bug' if bug else 'off', 'ok' if ok else '-1', 'count-need=%+d' % (c - len(out)))
        tab[key] += 1
        k2 = ('bug' if bug else 'off', 'ok' if ok else '-1')
        worst[k2] = min(worst.get(k2, 99), sz - len(out))
    print('population %d names; need = |(enc s).1| (the bytes the writer writes, also on -1)' % len(pop))
    for k in sorted(tab):
        print('  %-4s %-3s %-14s %5d' % (k[0], k[1], k[2], tab[k]))
    for k in sorted(worst):
        print('  min(size_p2 - need) on %s/%s: %d' % (k[0], k[1], worst[k]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
