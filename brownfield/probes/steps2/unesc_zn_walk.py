#!/usr/bin/env python3
"""STATUS-vir row 1034, first act (PRICE-STEPS-Z-PACKED.md): a MODEL run of a COUNT rule for packed strings over the printer log of sudo's fixed
unescape loop (logs/bf-1270.log). Row 1032 showed that StepsCheckZK's assumption ("the cell at index + Z - 1 is 0") cannot be carried over the
edge 16 -> 1, which steps past a NUL. No Lean is run; nothing here is a claim about a checker that exists.

The assumption modelled, ZN(x, Z, nz) at a label: at least x of the src cells index .. index + Z - 1 are 0, they lie in the capability, and the
first nz of them are not 0. So Z >= nz + x at every label that assumes it. The rules that differ from row 1024's:
  N-KNOWN  on entry (and after a test of x) Z's low end is at least nz + (x's low end).
  N-TEST   a test that says the cell loaded at index + c is not 0 raises nz to nz + 1 when c = nz; any other outcome says nothing.
  N-CALL   index + c, x less d. The c cells left behind hold at most c - min(c, nz) zeros, so d must be at least that; c <= nz + (x's low end);
           the callee's nz is at most max(nz - c, 0); its Z is the caller's less c.
  N-STORE  a store is accepted only at the claim's dst words (no dst cell has the address of a src cell that ZN speaks of: the start's premise).
A label on the tail assumes nothing and has rate 0. The nz of each label is DERIVED (the greatest one its calls allow); the rate is the least one
with a fixpoint, by a binary search. The CONTROLS each take one rule away, or change one word of one edge, and must be refused at the label named.
usage (from brownfield/): python3 -I -B probes/steps2/unesc_zn_walk.py logs/bf-1270.log"""
import copy, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cares_z_walk as W
S, Z = W.S, W.Z
M64 = W.M64
PX, PI, PB, PL, PDB, PDL = 4, 6, 10, 11, 8, 9       # unesc_census.out's MAIN words: x, the index, from's base and length, the dst's

_items = W.items_of


def items_of(s):
    """label 18's bare-word test (`w12@935`) is read as an item of its own kind, which the walk refuses on the loop and skips on the tail"""
    toks = [t.strip() for t in s.strip().split(' ; ')] if s.strip() else []
    out = []
    for t in toks:
        m = re.fullmatch(r'(NOT )?(w\d+)@(\d+)', t)
        out += [dict(kind='bare', text=m[2], at=int(m[3]))] if m else _items(t)
    return out


class Refuse(Exception):
    pass


def run_path(k, p, D, rules, need=None, a=None):
    """walk one path from label k; returns (c, nz at the end, x box) at a loop call, else None. need(v) collects the least a(k)."""
    e = D[k]
    bx, nz = e['bx'], e['nz']
    zlow = lambda: (nz + bx[0]) if rules['known'] else 0
    cells = {}
    req = (lambda at: need(at - e['rz'] * zlow())) if need else (lambda at: None)
    for it in p['items']:
        if it['kind'] in ('test', 'load', 'let', 'endlet'):
            req(it['at'])
        if it['kind'] == 'bare':
            if e['zn']:
                raise Refuse('a bare-word test on the loop')
        elif it['kind'] == 'load':
            c = S.idx_off(it['idx'], e['pi']) if e['pi'] is not None else None
            src = it['base'] == f'w{PB}' and it['len'] == f'w{PL}'
            cells[f"M{it['cap']}[{it['idx']}]"] = c if (src and e['zn'] and c is not None and c >= 0) else None
        elif it['kind'] == 'store':
            if e['zn'] and not (it['base'] == f'w{PDB}' and it['len'] == f'w{PDL}'):
                raise Refuse(f'N-STORE: a store to base {it["base"]} length {it["len"]}')
        elif it['kind'] == 'test':
            zt = Z.z_test(it['text'])
            if zt is not None:
                tok, zero_truth = zt
                if rules['test'] and (not it['neg']) != zero_truth and cells.get(tok) is not None and cells[tok] == nz:
                    nz += 1
            elif '<' not in it['text']:
                r = S.x_test(it['text'], e['px'], bx, W.RULES)
                if r is not None:
                    Sx, neg = r
                    bx = S.refine(bx, Sx, (not neg) ^ it['neg'])
                    if bx[1] < bx[0]:
                        return None
    if p['kind'] == 'refused':
        raise Refuse('the printer refused this path')
    if p.get('nontail'):
        raise Refuse('a non-tail call')
    if p['kind'] == 'fault':
        return None
    if p['kind'] == 'ret':
        req(p['price'])
        return None
    e2 = D[p['to']]
    if not e2['zn']:                                     # the tail assumes nothing: its a is a constant
        if need:
            need(p['price'] + a[p['to']] - e['rz'] * zlow())
        return None
    if not e['zn']:
        raise Refuse(f'-> {p["to"]}: the caller assumes nothing, the callee does')
    dx = S.x_off(p['words'].get(e2['px']), e['px'])
    if dx is None or dx > 0:
        raise Refuse(f'-> {p["to"]}: N-CALL: x is {p["words"].get(e2["px"])}')
    if not (e2['bx'][0] - dx <= bx[0] and bx[1] <= e2['bx'][1] - dx):
        raise Refuse(f'-> {p["to"]}: X-CALL: x box {bx} less {-dx}, callee box {e2["bx"]}')
    ti = p['words'].get(e2['pi'])
    c = int(ti) if (e['pi'] is None and re.fullmatch(r'\d+', ti or '')) else (S.idx_off(ti, e['pi']) if ti else None)
    if c is None or c < 0:
        raise Refuse(f'-> {p["to"]}: N-CALL: the index is {ti}')
    if any(p['words'].get(w) != f'w{w}' for w in (PB, PL, PDB, PDL)):
        raise Refuse(f'-> {p["to"]}: N-CALL: the src or dst words change')
    lost = c - min(c, nz)                                # how many of the cells left behind may be 0
    if -dx < lost:
        raise Refuse(f'-> {p["to"]}: N-CALL: index +{c} may leave {lost} zero behind, x goes down by {-dx}')
    if c > nz + bx[0]:
        raise Refuse(f'-> {p["to"]}: N-CALL: index +{c}, Z known only to be >= {nz + bx[0]}')
    if e2['nz'] > max(nz - c, 0):
        raise Refuse(f'-> {p["to"]}: N-CALL: the callee assumes nz {e2["nz"]}, passed {max(nz - c, 0)}')
    if need:
        if e2['rz'] > e['rz']:
            raise Refuse(f'-> {p["to"]}: the callee has the greater rate')
        need(p['price'] + a[p['to']] - e2['rz'] * c - (e['rz'] - e2['rz']) * zlow())
    return c, nz, bx


def design(labels, loop, rz, nz, rules):
    D = {}
    for k in labels:
        on = k in loop or k == 0
        D[k] = dict(px=PX, pi=PI, zn=on, rz=rz if on else 0, nz=nz.get(k, 0), bx=(0, M64) if k in (0, 1) or not on else (1, M64))
    D[0] = dict(D[0], px=2, pi=None)
    return D


def derive_nz(labels, loop, rules):
    """the greatest nz at each loop label that every call into it can pass (label 0 and what it calls start at 0)"""
    nz = {k: 3 for k in loop}
    nz[0] = 0
    for _ in range(50):
        old = dict(nz)
        D = design(labels, loop, 0, nz, rules)
        got = {k: [] for k in loop}
        for k in [0] + loop:
            for p in labels[k]:
                if p['kind'] == 'call' and p['to'] in loop:
                    D2 = copy.deepcopy(D)
                    D2[p['to']]['nz'] = 0
                    try:
                        r = run_path(k, p, D2, dict(rules, known=True))
                    except Refuse:
                        r = None
                    if r is not None:
                        got[p['to']].append(max(r[1] - r[0], 0))
        for k in loop:
            nz[k] = min(got[k]) if got[k] else 0
        if nz == old:
            return nz
    raise SystemExit('nz: no fixpoint')


def structure(labels, D, rules):
    bad = []
    for k in sorted(labels):
        for j, p in enumerate(labels[k]):
            try:
                run_path(k, p, D, rules)
            except Refuse as ex:
                bad.append((k, j, str(ex)))
    return bad


def least_a(labels, D, rules, iters=400):
    a = {k: 0 for k in labels}
    for _ in range(iters):
        ch = False
        for k in labels:
            for p in labels[k]:
                best = []
                run_path(k, p, D, rules, need=best.append, a=a)
                m = max(best, default=0)
                if m > a[k]:
                    a[k] = m
                    ch = True
        if not ch:
            return a
    return None


def solve(labels, loop, rules):
    nz = derive_nz(labels, loop, rules)
    bad = structure(labels, design(labels, loop, 0, nz, rules), rules)
    if bad:
        return nz, bad, None, None
    lo, hi = 0, 10 ** 7
    if least_a(labels, design(labels, loop, hi, nz, rules), rules) is None:
        return nz, bad, None, None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if least_a(labels, design(labels, loop, mid, nz, rules), rules) is None:
            lo = mid
        else:
            hi = mid
    return nz, bad, hi, least_a(labels, design(labels, loop, hi, nz, rules), rules)


def main():
    W.items_of = items_of
    main_, labels = W.parse(sys.argv[1])
    last = 18
    labels = {k: v for k, v in labels.items() if k <= last}
    G = W.graph(labels)
    loop = sorted(k for k in labels if k in W.reach(G, k))
    tail = sorted(k for k in labels if k not in loop and k != 0)
    ALL = dict(known=True, test=True)
    print(f'unesc_zn_walk.py on {os.path.basename(sys.argv[1])}: labels 0..{last}, paths {sum(map(len, labels.values()))}; loop {loop}; tail {tail}')
    nz, bad, rz, a = solve(labels, loop, ALL)
    print('nz derived:', {k: nz[k] for k in loop})
    print('refused:', bad or 'none')
    print('least rate:', rz)
    if a:
        print('a:', a)
        print(f'the bound: MAIN price {main_["price"]} + a(0) {a[0]} + {rz} Z = {main_["price"] + a[0]} + {rz} Z, where Z = the last NUL + 1')
        lower = least_a(labels, design(labels, loop, rz - 1, nz, ALL), ALL)
        print(f'at rate {rz - 1}:', 'no fixpoint' if lower is None else 'A FIXPOINT (the search is wrong)')
    ok = not bad and rz is not None

    def control(name, labels2, rules, want):
        nonlocal ok
        n2, b2, r2, _ = solve(labels2, loop, rules)
        at = sorted({k for k, _, _ in b2})
        good = at == want
        ok &= good
        print(f'control {name}: refused at {at} (want {want}){"" if good else "  <-- NOT AS WANTED"}; {b2[0][2] if b2 else f"rate {r2}"}')

    control('no N-TEST (no memory of a nonzero cell)', labels, dict(ALL, test=False), [9, 12])
    L = copy.deepcopy(labels)
    for p in L[16]:
        if p['kind'] == 'call' and p['to'] == 1:
            p['words'][PX] = f'w{PX}'
    control('16 -> 1 without x less 1', L, ALL, [16])
    L = copy.deepcopy(labels)
    for p in L[12]:
        if p['kind'] == 'call' and p['to'] == 3:
            p['words'][PI] = f'w{PI}+2*'
    control('12 -> 3 with the index plus 2', L, ALL, [12])
    L = copy.deepcopy(labels)
    n = 0
    for p in L[5]:
        for it in p['items']:
            if it['kind'] == 'test' and Z.z_test(it['text']) is not None:
                it['neg'] = not it['neg']
                n += 1
    assert n, 'label 5 has no zero test'
    # typed [9] before the first run, and wrong: 9 -> 10 leaves one cell behind and still has nz 1 for it; what is lost is the nz that 10 hands to 12
    control("label 5's zero test with its outcomes exchanged", L, ALL, [12])
    print('UNESC-ZN-END', 'ok' if ok else 'NOT ok')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
