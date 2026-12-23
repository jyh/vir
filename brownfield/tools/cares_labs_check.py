#!/usr/bin/env python3
"""tools/cares_labs_check.py — STATUS-vir row 709 step 5 (PREDICTIONS-CARES-ITEM5 design check, no Lean).
usage: python3 -I tools/cares_labs_check.py <this tools dir>

p1's writer (c-ares 1.11.0, `int len`) faults where its count's `len++` would pass INT_MAX = 2^31 - 1 (T: `chk addNsw .w32`;
ERRATUM E1). The Lean domain clause is `labsLt B s`: every label the writer's scan REACHES counts under B bytes (escapes
applied), and a label over 63 bytes ends the scan (-1), so no later label is reached. This checks, at SCALED bounds B (the
population's labels are short), that the clause is EXACT: p1's writer model with its overflow at B faults on a name iff
`labsLt B` is false for it. Two mutants must fire: M1 reads `C <= B` (one more count allowed), M2 drops the 63 disjunct (every
label, reached or not, is bounded).

The writer model is cares_xm_native.model's text with ONE change, the `len++` guard; the room is p2's, strlen + 2 (item 5's).
Population: cares_native.names() (5,471) plus EXTRA, the long-label names that reach the 63 disjunct at B in BIG."""
import sys
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402
import cares_xm_native as X  # noqa: E402
from cares_enc_check import lab  # noqa: E402

SMALL = [1, 2, 3, 4, 5, 6, 7]
BIG = [63, 64, 65, 66, 70, 71]
A = [97]
EXTRA = [A * 64 + [46] + A * 70, A * 10 + [46] + A * 70, A * 70, A * 65, A * 64, A * 63 + [46] + A * 66,
         [92, 46] * 33 + [46] + A * 70, A * 62 + [92] + A * 3]


def model_ovf(name, out, B):
    """cares_xm_native.model with the count's `len++` faulting when len = B - 1 (INT_MAX at B = 2^31)."""
    nb = name + [0]
    q, buf = 0, [X.FILL] * out

    def rd(i):
        if not 0 <= i < len(nb):
            raise X.Fault('READ', 'name', i)
        return X.sx8(nb[i])

    def wr(v):
        nonlocal q
        if not 0 <= q < out:
            raise X.Fault('WRITE', 'out', q)
        buf[q] = v % 256
        q += 1
    try:
        n = 0
        if rd(n) == 46 and rd(n + 1) == 0:
            n += 1
        while rd(n):
            if rd(n) == 46:
                return ('DONE', -1, buf)
            ln, p = 0, n
            while rd(p) and rd(p) != 46:
                if rd(p) == 92 and rd(p + 1) != 0:
                    p += 1
                if ln == B - 1:
                    raise X.Fault('OVF', 'len', p)
                ln += 1
                p += 1
            if ln > 63:
                return ('DONE', -1, buf)
            wr(ln)
            p = n
            while rd(p) and rd(p) != 46:
                if rd(p) == 92 and rd(p + 1) != 0:
                    p += 1
                wr(nb[p])
                p += 1
            if not rd(p):
                break
            n = p + 1
        wr(0)
        return ('DONE', q, buf)
    except X.Fault as f:
        return ('FAULT',) + f.args


def labsLt(B, s, mut=None):
    """The Lean `labsLt` (GreenCaresP1V2), transcribed: encW's recursion; a '.' where a label starts ends it (True)."""
    if not s:
        return True
    if s[0] == 46:
        return True
    l, rest = lab(s)
    ok = len(l) <= B if mut == 'M1' else len(l) < B
    if mut == 'M2':
        return ok and labsLt(B, rest[1:], mut)
    return ok and (len(l) > 63 or labsLt(B, rest[1:], mut))


def main():
    pop = CN.names() + EXTRA
    print('population: %d names (cares_native %d + EXTRA %d); room strlen + 2' % (len(pop), len(pop) - len(EXTRA), len(EXTRA)))
    bad = 0
    fired = {'M1': 0, 'M2': 0}
    other = 0
    for B in SMALL + BIG:
        ovf = dis = 0
        for nm in pop:
            mo = model_ovf(nm, len(nm) + 2, B)
            f = mo[0] == 'FAULT' and mo[1] == 'OVF'
            if mo[0] == 'FAULT' and mo[1] != 'OVF':
                other += 1
            ovf += f
            if f == labsLt(B, nm):
                dis += 1
                if dis <= 3:
                    print('  DIFFER B=%d %r model=%r labsLt=%r' % (B, nm, mo[:2], labsLt(B, nm)))
            for m in fired:
                if f == labsLt(B, nm, m):
                    fired[m] += 1
        bad += dis
        print('B=%d: the model faults (OVF) on %d; labsLt false on %d; disagreements %d' %
              (B, ovf, sum(1 for nm in pop if not labsLt(B, nm)), dis))
    print('non-OVF faults at strlen + 2: %d (must be 0: p1 writer is safe in p2 room off the overflow)' % other)
    for m, k in fired.items():
        print('mutant %s: disagrees on %d (name, B) pairs: %s' % (m, k, 'FIRES' if k else 'DOES NOT FIRE'))
    print('VERDICT: %s' % ('EXACT (0 disagreements; both mutants fire)' if bad == 0 and other == 0 and all(fired.values())
                           else 'NOT EXACT'))
    return 0 if bad == 0 and other == 0 and all(fired.values()) else 1


if __name__ == '__main__':
    sys.exit(main())
