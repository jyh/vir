#!/usr/bin/env python3
"""tools/cares_rel_check.py — STATUS-vir row 709 step 6 S6d design check (no Lean; run before the pin).
usage: python3 -I tools/cares_rel_check.py <this tools dir>

The list-form definitions S6d's Lean will state, transcribed, checked on cares_native's population before any Lean:
  escEnd l   : the label scan (lab's own) ends at the list's end on an escape pair whose escaped byte is '.';
  endsEscL s : encW's recursion reaches a last label whose scan ends that way (cares_native.ends_esc, on the D4 input);
  cntL s     : 1 + lc s + (1 unless s is empty or its last byte is '.'), cares_count's value (cntK on the list);
and the relation:  need s = |(enc s).1|;  not endsEscL s -> need s <= cntL s;  endsEscL s -> need s = cntL s + 1.
Mutant E1 drops the '.' test in escEnd (any escaped last byte); mutant E2 drops the 63 clause in endsEscL."""
import sys
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402
from cares_enc_check import enc, lab  # noqa: E402
from cares_count_check import lc  # noqa: E402


def escEnd(l, mut=None):
    if len(l) < 2:
        return False
    b, c, r = l[0], l[1], l[2:]
    if b == 46:
        return False
    if b == 92:
        return (c == 46 or mut == 'E1') if not r else escEnd(r, mut)
    return escEnd(l[1:], mut)


def endsEscW(s, mut=None):
    if not s or s[0] == 46:
        return False
    l, rest = lab(s)
    if len(l) > 63 and mut != 'E2':
        return False
    if not rest:
        return escEnd(s, mut)
    return endsEscW(rest[1:], mut)


def endsEscL(s, mut=None):
    return endsEscW([] if s == [46] else s, mut)


def cntL(s):
    return 1 + lc(s) + (1 if s and s[-1] != 46 else 0)


def main():
    pop = CN.names()
    d_ends = sum(1 for s in pop if endsEscL(s) != CN.ends_esc(s))
    m1 = sum(1 for s in pop if endsEscL(s, 'E1') != CN.ends_esc(s))
    m2 = sum(1 for s in pop if endsEscL(s, 'E2') != CN.ends_esc(s))
    d_cnt = sum(1 for s in pop if cntL(s) != CN.count_p1(s))
    off_bad = sum(1 for s in pop if not endsEscL(s) and len(enc(s)[0]) > cntL(s))
    on_bad = sum(1 for s in pop if endsEscL(s) and len(enc(s)[0]) != cntL(s) + 1)
    n_on = sum(1 for s in pop if endsEscL(s))
    print('population %d; endsEscL vs cares_native.ends_esc: %d disagreements (mutant E1 %d, E2 %d); cntL vs count_p1: %d'
          % (len(pop), d_ends, m1, m2, d_cnt))
    print('off the bug: need > cntL on %d names; on the bug (%d names): need != cntL + 1 on %d' % (off_bad, n_on, on_bad))
    ok = d_ends == 0 and m1 > 0 and m2 > 0 and d_cnt == 0 and off_bad == 0 and on_bad == 0
    print('VERDICT: %s' % ('HOLDS (definitions agree with the instrument; both mutants fire; the relation holds)' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
