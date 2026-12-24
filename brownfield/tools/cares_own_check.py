#!/usr/bin/env python3
"""tools/cares_own_check.py: row 1115 (PREDICTIONS-CARES-OWN, OW1), asked before the pin, no Lean.
usage: python3 -I tools/cares_own_check.py <this tools dir>          a few seconds

The other half of cares_rel_check.py's relation, for a name ON the bug of CVE-2016-5180 (`endsEscL`: the writer accepts it AND the name ends on an escaped '.', with no closing dot behind it; so A below
restates the definition and is no result, as the non-author read of row 1115 found):
  A  the writer's specification accepts it:           (enc s).2
  B  its bytes are ONE more than c-ares 1.11.0's count: |(enc s).1| = cntL s + 1
  C  and the byte that does not fit is the last, a 0:   (enc s).1 ends in 0
and for EVERY name:  |(enc s).1| > cntL s  exactly when the name is on the bug.
Two populations: cares_native's (every name of up to 6 bytes over 'a' '.' '\\' 0xae, and ten long ones), and a second one that
it does not hold: every name of up to 10 bytes over '.' '\\' 'a', and families around the limit of 63 bytes for a label.
Mutants, each has to fail on a name: E1 (any escaped last byte counts as the bug) against B; E2 (the limit of 63 is dropped)
against A; "two more bytes" against B; "the last byte is '.'" against C.
LIMITS: these are the definitions that the Lean specification states, transcribed by hand (cares_rel_check.py holds them against
the native runs of cares_native.py on the first population only); a count of names, not a proof; the second population has no
byte of 128 or more.
Exit 0 iff every claim holds on every name and every mutant fails on one."""
import itertools
import sys
sys.setrecursionlimit(10000)
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402
from cares_enc_check import enc  # noqa: E402
from cares_rel_check import endsEscL, cntL  # noqa: E402


def second():
    a = [97]
    P = [list(t) for n in range(11) for t in itertools.product([46, 92, 97], repeat=n)]
    for L in range(60, 67):
        P += [a * L + [92, 46], a * L + [46, 92, 46], [92, 46] + [46] + a * L + [92, 46], a * L + [92, 92, 92, 46], a * L + [92, 46, 46]]
    P += [[92, 46] * k for k in range(1, 67)]
    P += [[97, 46] * j + [92, 46] for j in (1, 50, 100)]
    return P


def judge(tag, pop):
    on = [s for s in pop if endsEscL(s)]
    E = {id(s): enc(s) for s in pop}
    a = sum(1 for s in on if not E[id(s)][1])
    b = sum(1 for s in on if len(E[id(s)][0]) != cntL(s) + 1)
    c = sum(1 for s in on if not E[id(s)][0] or E[id(s)][0][-1] != 0)
    iff = sum(1 for s in pop if (len(E[id(s)][0]) > cntL(s)) != endsEscL(s))
    m1 = sum(1 for s in pop if endsEscL(s, 'E1') and len(E[id(s)][0]) != cntL(s) + 1)
    m2 = sum(1 for s in pop if endsEscL(s, 'E2') and not E[id(s)][1])
    m3 = sum(1 for s in on if len(E[id(s)][0]) != cntL(s) + 2)
    m4 = sum(1 for s in on if not E[id(s)][0] or E[id(s)][0][-1] != 46)
    rej = sum(1 for s in pop if not E[id(s)][1])
    print('%s: %d names, %d refused, %d on the bug; of these not accepted %d, bytes != count + 1 on %d, last byte not 0 on %d; '
          'of all, "more bytes than the count" differs from "on the bug" on %d' % (tag, len(pop), rej, len(on), a, b, c, iff))
    print('%s mutants: E1 fails on %d, E2 on %d, "two more" on %d of %d, "last is a dot" on %d of %d' % (tag, m1, m2, m3, len(on), m4, len(on)))
    return a == b == c == iff == 0 and len(on) > 0 and m1 > 0 and m2 > 0 and m3 == len(on) and m4 == len(on), len(on)


def main():
    ok1, n1 = judge('FIRST ', CN.names())
    ok2, n2 = judge('SECOND', second())
    ok = ok1 and ok2
    print('VERDICT: %s' % ('HOLDS (on the bug: accepted, one byte more than the count, and that byte a 0; off it: no more than the count)' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
