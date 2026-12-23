#!/usr/bin/env python3
"""tools/cares_count_check.py — STATUS-vir row 709 step 6 S6b design check (no Lean; run BEFORE the pin).
usage: python3 -I tools/cares_count_check.py <this tools dir>

(1) The Lean spec of p1's count, transcribed: lc s counts the bytes with an escape pair (92, c) as one; cntS s = 1 + lc s, plus 1
    unless s is empty or its LAST byte is '.' (cares_count.c's `*(p - 1) != '.'`, a raw byte). Compared with
    cares_native.count_p1 (the instrument scored against native and T in row 708) on cares_native's population. Mutant C1 reads
    the escape as two bytes; mutant C2 drops the final +1.
(2) The domain: cares_count's `int len` starts at 1 and steps by one to cntS s; `len++` faults at len = B - 1 (INT_MAX at
    B = 2^31). At scaled B the model faults iff cntS s >= B, i.e. the clause cntS s < B is EXACT. Mutant D1 reads the clause as
    lc s < B (bytes counted, the final +1 ignored)."""
import sys
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402


def lc(s):
    if not s:
        return 0
    if len(s) >= 2 and s[0] == 92:
        return 1 + lc(s[2:])
    return 1 + lc(s[1:])


def cntS(s, mut=None):
    k = 1 + (2 * sum(1 for _ in s) - lc(s) if mut == 'C1' else lc(s))
    if mut != 'C2' and s and s[-1] != 46:
        k += 1
    return k


def model_ovf(s, B):
    """cares_count.c over s (bytes before the NUL) with `len++` faulting at len = B - 1."""
    nb = s + [0]
    ln, p = 1, 0
    while nb[p]:
        if nb[p] == 92 and nb[p + 1] != 0:
            p += 1
        if ln == B - 1:
            return 'OVF'
        ln += 1
        p += 1
    if nb[0] and nb[p - 1] != 46:
        if ln == B - 1:
            return 'OVF'
        ln += 1
    return ln


def main():
    pop = CN.names()
    bad = sum(1 for s in pop if cntS(s) != CN.count_p1(s))
    m1 = sum(1 for s in pop if cntS(s, 'C1') != CN.count_p1(s))
    m2 = sum(1 for s in pop if cntS(s, 'C2') != CN.count_p1(s))
    print('(1) population %d: cntS against cares_native.count_p1: %d disagreements; mutant C1 %d, mutant C2 %d'
          % (len(pop), bad, m1, m2))
    dis = d1 = 0
    for B in range(2, 12):   # B = 1 is degenerate: len starts at 1, above the scaled INT_MAX 0 (the first run used 1..11: 5,471 false disagreements, one per name)
        for s in pop:
            f = model_ovf(s, B) == 'OVF'
            dis += f != (cntS(s) >= B)
            d1 += f != (1 + lc(s) >= B)
    print('(2) scaled B in 2..11: the model overflows iff cntS s >= B: %d disagreements; mutant D1 (1 + lc s >= B) %d' % (dis, d1))
    ok = bad == 0 and m1 > 0 and m2 > 0 and dis == 0 and d1 > 0
    print('VERDICT: %s' % ('EXACT (0 disagreements; all three mutants fire)' if ok else 'NOT EXACT'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
