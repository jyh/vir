#!/usr/bin/env python3
"""dn_m2_v112_census.py — STATUS-vir row 878 (no Lean): WHERE the agent-written musl fix M2 and upstream's v1.1.2 meet the same
post, measured on the MODELS before any statement is written (the price PRICE-MUSL-M2-VERSIONS-V112 reads its counts).

usage: python3 -I tools/dn_m2_v112_census.py            (from any cwd; reads tools/ and object-MUSL/ beside it; no build)

What it compares, per case (msg, src, space; end = len(msg), B1 as in the census): v1.1.2's spec `dn_spec.spec` (the mirror
checked against v1.1.2's NATIVE binary on the 611 census cases, row 843) against M2's spec `dn_spec.specM2` at its proved fuel
`boundM2` (the mirror checked against M2's NATIVE object on 616 cases, row 864). The post `PostDn` fixes the return value AND
dest's written cells, so two outcomes AGREE iff (ret, written) are equal; a -1 against a -1 with different cells DIFFERS.

The candidate domain BACK2, along v1.1.2's own walk (the planned `DNS.dnBack2`): every pointer it follows inside the message
points strictly BACK (j < p: M2 refuses any other); its walk ends before v1.1.2's iteration bound (end + 1) // 2 runs out (M2
has no counter); and no label is refused by v1.1.2's clamped room (cap 254) that M2's room (cap 256) would accept. A case
outside it is classed by the FIRST clause it breaks: FWD, BOUND or CLAMP. The theorem it prices: inside BACK2, M2's spec at
boundM2 returns v1.1.2's spec value (so dn_total and dnM2_total meet one post). 0 exceptions inside is the requirement.

MUTANTS (the census is validated by its ability to fail): each drops ONE clause (reads that class as inside). Each must show
exceptions on the populations or on the three CONSTRUCTED cases (one per clause, printed), else the census REFUSES (rc 1).
Populations: the census + EXTRA (musl_fix_candidates.cases: dn_census's 611 + its 5), musl_fix_candidates.random_pop(200000,
861) (lengths 1..48, so no name reaches the clamp band: CLAMP is exercised by its constructed case only; stated, not hidden).
"""
import importlib.util
import os
import sys
from collections import Counter

BF = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load(path, name, argv=None):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        sp.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


ds = load(os.path.join(BF, 'tools', 'dn_spec.py'), 'dn_spec', ['dn_spec.py'])
mfc = load(os.path.join(BF, 'tools', 'musl_fix_candidates.py'), 'mfc', ['musl_fix_candidates.py'])
dnc = load(os.path.join(BF, 'object-MUSL', 'dn_census.py'), 'dn_census', ['dn_census.py', '/nonexistent'])
C2, CM = ds.CLAMP, ds.CLAMP1


def back2(msg, end, src, space):
    """'IN', or the first clause v1.1.2's walk breaks: 'FWD', 'BOUND', 'CLAMP'. Mirrors ds.spec's branches exactly."""
    cap2 = C2 if space > C2 else space
    capm = CM if space > CM else space
    if src == end or msg[src] == 0:
        return 'IN'
    p, nout = src, 0
    for _ in range(ds.bound(end)):
        b = msg[p]
        if b & 0xC0:
            if p + 1 == end:
                return 'IN'
            j = ((b & 0x3F) << 8) | msg[p + 1]
            if j >= end:
                return 'IN'
            if not j < p:
                return 'FWD'
            p = j
        elif b:
            if b + 1 >= end - p:
                return 'IN'
            if b + 1 > cap2 - nout:
                return 'CLAMP' if b + 1 <= capm - nout else 'IN'
            nout += b + 1
            p += b + 1
        else:
            return 'IN'
    return 'BOUND'


def outcome(r):
    return 'RET>=0' if r[0] >= 0 else 'RET-1'


def run(label, cs, tally):
    cls = Counter()
    agree = Counter()
    kinds = Counter()
    none = 0
    first = {}
    for name, msg, src, space in cs:
        end = len(msg)
        a = ds.spec(msg, end, src, space)
        m = ds.specM2(msg, end, src, space, ds.boundM2(src, space))
        if m is None:
            none += 1
            continue
        k = back2(msg, end, src, space)
        ok = (m[0], m[1]) == (a[0], a[1])
        cls[k] += 1
        agree[(k, ok)] += 1
        kinds[(k, outcome(a), outcome((m[0], m[1])), ok)] += 1
        if not ok and k not in first:
            first[k] = (name, src, space, (a[0], len(a[1])), (m[0], len(m[1])))
        tally[k] += 0 if ok else 1
    print('== %s: %d cases; specM2 at boundM2 ended on all but %d' % (label, sum(cls.values()) + none, none))
    for k in ('IN', 'FWD', 'BOUND', 'CLAMP'):
        print('   %-5s %7d cases: agree %7d, differ %6d%s' % (k, cls[k], agree[(k, True)], agree[(k, False)],
                                                            '   first differing %s' % (first[k],) if k in first else ''))
    for key in sorted(kinds):
        print('     %-5s v1.1.2 %-6s M2 %-6s %-6s %7d' % (key[0], key[1], key[2], 'AGREE' if key[3] else 'DIFFER', kinds[key]))
    return none


CONSTRUCTED = [
    ('K-FWD (census EXTRA X4: a pointer forward to "a")', [0xC0, 0x02, 1, 0x61, 0], 0, 10),
    ('K-BOUND (label "a", then a pointer back to it)', [1, 0x61, 0xC0, 0x00], 0, 10),
    ('K-CLAMP (four 63-byte labels, 256 cells, space 300)', sum([[63] + [0x61] * 63 for _ in range(4)], []) + [0], 0, 300),
]


def main():
    tally = Counter()
    nones = 0
    census = mfc.cases(dnc)
    nones += run('census+EXTRA', census, tally)
    nones += run('random 200000 (seed 861)', mfc.random_pop(200000, 861), tally)
    nones += run('constructed (one per clause)', [(n, m, s, sp) for n, m, s, sp in CONSTRUCTED], tally)
    print('== per constructed case:')
    for name, msg, src, space in CONSTRUCTED:
        end = len(msg)
        a = ds.spec(msg, end, src, space)
        m = ds.specM2(msg, end, src, space, ds.boundM2(src, space))
        print('   %s: back2 %s; v1.1.2 (%d, %d cells); M2 (%d, %d cells)' % (name, back2(msg, end, src, space), a[0], len(a[1]),
                                                                          m[0], len(m[1])))
    print('== THEOREM (inside BACK2, M2 = v1.1.2): exceptions %d' % tally['IN'])
    bad = tally['IN'] != 0 or nones != 0
    for k in ('FWD', 'BOUND', 'CLAMP'):
        print('== MUTANT drop-%s (its class read as inside): exceptions %d -> %s' % (k, tally[k], 'RED' if tally[k] else 'GREEN'))
        bad = bad or tally[k] == 0
    print('VERDICT: %s' % ('REFUSED (an exception inside, a None, or a mutant that stays green)' if bad else
                           'OK (0 inside; every mutant red)'))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
