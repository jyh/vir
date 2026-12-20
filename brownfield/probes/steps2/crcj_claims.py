#!/usr/bin/env python3
"""STATUS-vir row 1026 (PRICE-STEPS-CRC32-J, before any instance line). The claims model for crc32_z's terms under StepsCheck2K, with
one word tracked: adlerj_claims.py's (row 1025) parser, exact prices, corner rule, least-a fixpoint and refusals, imported by path and
used as they are; this file adds only crc32_z's DESIGN and its run. The design (an input, as row 992's cvT): word 2 (len) at label 0,
word 5 (the copy that counts down) elsewhere; label 4 (inside `while (len >= 8)`) boxed at len >= 8, labels 5 to 7 (the last bytes)
at len <= 7, label 7 at len >= 1; the rates READ FROM THE LOG'S CYCLES: the 8-byte trip 3 -> 4 -> 3 over 8, rounded up, and the
one-byte trip 6 -> 7 -> 6. A second word is free (rate 0, every word: StepsCheck2's NA4 form), so the table is StepsCheck2K's.
Prints the exact word prices, the rates, the least a of each claim, the bound, the controls CJX1 (the 8-byte rate one less), CJX2
(the one-byte rate one less), CJX6 (StepsCheck2 itself: no let-block), and the table for Lean.
Usage (from brownfield/): python3 -I -B probes/steps2/crcj_claims.py logs/bf-1307.log plain|hardened [N]"""
import importlib.util, os, sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('adlerj_claims', os.path.join(here, 'adlerj_claims.py'))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
M64 = m.M64


def design_for(labels):
    def ep(a, b):
        return max(p['price'] for p in labels[a] if p['kind'] == 'call' and p['to'] == b)
    r8 = -(-(ep(3, 4) + ep(4, 3)) // 8)
    r1 = ep(6, 7) + ep(7, 6)
    full = (0, M64)
    D = {k: ({5: 0}, {5: full}) for k in labels}
    D[0] = ({2: r8}, {2: full})
    for k in (2, 3):
        D[k] = ({5: r8}, {5: full})
    D[4] = ({5: r8}, {5: (8, M64)})
    for k in (5, 6):
        D[k] = ({5: r1}, {5: (0, 7)})
    D[7] = ({5: r1}, {5: (1, 7)})
    return D, r8, r1


def main():
    log, m.TERM = sys.argv[1], sys.argv[2]
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    (mprice, mf, mn, mwords), labels = m.parse(log)
    print(f'TERM {m.TERM}: main price {mprice}, {mn} words: {mwords}')
    print(f'labels printed {len(labels)}; paths {sum(len(v) for v in labels.values())}; refused {sum(p["kind"] == "refused" for v in labels.values() for p in v)}')
    go = m.exact(labels, (2, 5))
    cost = {L: go(0, (L, None)) for L in range(N + 1)}
    D, r8, r1 = design_for(labels)
    print(f'rates read from the cycles: 8-byte trip {r8} a byte, one-byte trip {r1}')
    inc = sorted({cost[L + 8] - cost[L] for L in range(8, N - 8)})
    print(f'cost(len + 8) - cost(len) for len 8..{N - 9}: {inc}')
    a = m.least_a(labels, D)
    print('claims (label: rates, box, least a):')
    for k in sorted(D):
        print(f'  {k}: {D[k][0]} {D[k][1]} a={a[k]}')
    print(f'word program: {mprice} + {a[0]} + {r8} len = {mprice + a[0]} + {r8} len; machine (+3): {mprice + a[0] + 3} + {r8} len')
    worst = max(cost[L] - (a[0] + r8 * L) for L in cost)
    print(f'check: max over the {len(cost)} lengths of exact - claim(0) = {worst} (must be <= 0)')
    print('exact / bound (word program): ' + ', '.join(f'len {L}: {(mprice + cost[L]) / (mprice + a[0] + r8 * L):.4f}' for L in (8, 64, 512, N)))
    assert not m.failing(labels, D, a, m.TWIN), 'the least table must pass its own check'
    print(f'positive control: the rules accept the table: {not m.failing(labels, D, a, m.TWIN)}')

    def with_rate(old, new):
        D1 = {k: (dict(v[0]), dict(v[1])) for k, v in D.items()}
        for k in D1:
            for w in D1[k][0]:
                if D1[k][0][w] == old:
                    D1[k][0][w] = new
        return D1
    k8 = [k for k in D if r8 in D[k][0].values()]
    k1 = [k for k in D if r1 in D[k][0].values()]
    print(f'CX1 rate {r8} -> {r8 - 1} at labels {k8}: fails at {m.failing(labels, with_rate(r8, r8 - 1), a, m.TWIN)}')
    print(f'CX2 rate {r1} -> {r1 - 1} at labels {k1}: fails at {m.failing(labels, with_rate(r1, r1 - 1), a, m.TWIN)}')
    print(f'CX6 StepsCheck2 itself (no let-block, no FAULT leaf): fails at {m.failing(labels, D, a, dict(m.TWIN, letblock=False))}')
    print('claims table for Lean (label: pos x, pos y, a, rate x, rate y, x lo, x hi, y lo, y hi):')
    for k in range(max(p['to'] for kk in labels for p in labels[kk] if p['kind'] == 'call') + 1):
        rates, box = D[k]
        x = list(rates)[0]
        print(f'  {k}: {x}, -, {a[k]}, {rates[x]}, 0, {box[x][0]}, {box[x][1]}, -, -')


if __name__ == '__main__':
    main()
