#!/usr/bin/env python3
"""STATUS-vir row 1012 (PRICE-STEPS-STRLCPY-L, PREDICTIONS-STEPS-STRLCPY-Z). strlcpy's step bound in L, the index of src's first
zero, not in Ls, its capability's length. From the fourth printer's log (probes/steps2/StrlcpyPaths4.lean, bf-1257: the tested
cell is NAMED) and the second printer's (bf-1229, which strlcpy_claims.py reads), derive the claims table of the checker this row
pins (StepsCheckZ), by its rules, and the bound it gives; then test the bound on concrete runs and name the controls.

The measure. Row 1009's d = toNat (len - idx) goes down because a load that did not fault says d >= 1. Here the measure is Z: a
claim holds for every Z such that ZP: Z >= 1, the src cell at idx + Z - 1 is in the capability (0 <= idx + Z - 1 < len), its
low byte is 0 (the test's own reading: ofInt w8 of the word's toInt), and no cell of the dst capability has its address. Z counts
the cells left to scan, the zero's included. At label 0 the index is 0 and Z = L + 1. (A first cut had the zero at idx + Z: a
path that never assumes ZP and joins a claim that does, 4 -> 7, then paid the scan of the zero in the claim's constant; with
the zero's own cell counted in Z it is paid by rz, and the bound is never above row 1009's.) A claim assumes ZP only where its x is at most its threshold zx (an Int; -1: never): labels 7 and 8 are reached both
after the zero was copied (loop A broke: there is no zero ahead, and x = nleft >= 1) and after dst ran out (x = 0: loop B is
next), and only the second needs Z.
The rules (each the arm of the same name in StepsCheckZ.lean):
  X-MOP, X-TEST, X-CALL  as strlcpy_claims.py (StepsCheckL's), on x.
  D-IDX   the index word follows a checked AOp add or sub of a constant, as before.
  Z-LOAD  a load whose base and length words are the claim's src words (pb, pl), at index offset 0, where ZP is known on the box
          (its x high end <= zx), yields a CELL: if Z = 0 its low byte is 0.
  Z-TEST  a test eq (at any width) against 0 of the cell through ofInt w8, or through sext p8_32 of that, negated or not: where it
          says the low byte is not 0, Z is not 1, so Z >= 2 (the box's z low end becomes at least 2).
  Z-STORE a store's base and length words must be the claim's dst words (pdb, pdl): then ZP survives it. Any other store: refused.
  Z-CALL  (i) the callee's index is the caller's plus c, 0 <= c and c + 1 <= max 1 (the box's z low end), its src and dst words are the caller's, its
          Z is the caller's less c, and wherever the callee assumes ZP so does the caller (x' <= zx' implies x <= zx on the box);
          or (ii) the callee never assumes ZP on the box (zx' below its least x), and its Z is its box's z low end.
  D-ZERO  label 0 has no index word: the index is 0 and a constant index k reads as idx + k.
  Z-KNOWN where the box's x high end is at most zx, ZP holds, so Z >= 1: the box's z low end becomes at least 1 (at a label's
          entry and after every test that narrows x).
  CHECK   chk2's: the price so far at every test and load is at most the claim at the box's low corner; a return or call fits at
          the four corners.
Nothing here is typed from the code: prices, tests, loads, stores and words come from the logs.
usage (from brownfield/): python3 -I -B probes/steps2/strlcpy_z_claims.py logs/bf-1229.log logs/bf-1257.log
"""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strlcpy_claims as S   # parse, run_exact, refine, idx_off, x_off, x_test, TOK, M64, FULL

M64, FULL, TOK = S.M64, S.FULL, S.TOK
ZBIG = M64   # zx >= every x: ZP always assumed

# ---------------------------------------------------------------- the two logs are one program
def same_program(lab2, lab4):
    """the v4 log differs from the v2 log only in what a test prints for an unfollowed operand: v2 `?`, v4 `<…>`"""
    assert sorted(lab2) == sorted(lab4), 'label sets differ'
    named = 0
    for k in lab2:
        assert len(lab2[k]) == len(lab4[k]), f'label {k}: path counts differ'
        for p2, p4 in zip(lab2[k], lab4[k]):
            for key in ('kind', 'price', 'to', 'words', 'n'):
                assert p2.get(key) == p4.get(key), f'label {k}: {key} differs'
            assert len(p2['items']) == len(p4['items']), f'label {k}: item counts differ'
            for i2, i4 in zip(p2['items'], p4['items']):
                if i2['kind'] == 'test' and i2['text'] != i4['text']:
                    assert '?' in i2['text'] and '<' in i4['text'], (i2, i4)
                    named += 1
                else:
                    assert i2 == i4, (i2, i4)
    return named

# ---------------------------------------------------------------- the Z-TEST shape
CELL = r'<M(\d+)\[([^\]]+)\]>'
OF8 = r'<VIRL2\.MOp\.ofInt \(VIRL2\.Width\.w8\) ' + CELL + r'>'
SX = r'<VIRL2\.MOp\.sext \(VIRL2\.WPair\.p8_32\) ' + OF8 + r'>'
ZT = re.compile(r'^\[(!\()?(' + OF8 + '|' + SX + r') VIRL2\.Cmp\.eq\.VIRL2\.Width\.(w8|w16|w32|w64) 0\)?\]$')

def z_test(text):
    """(cell token, the truth value of the test where the low byte is 0) if the test has Z-TEST's shape, else None"""
    m = ZT.match(text)
    if not m:
        return None
    neg = bool(m.group(1))
    if neg != text.endswith(')]'):
        return None
    cap, idx = (m.group(3), m.group(4)) if m.group(3) is not None else (m.group(5), m.group(6))
    return f'M{cap}[{idx}]', (not neg)

# ---------------------------------------------------------------- the checker's rules
RULES = dict(xtest_off=True, ztest=True, zstore=True, zknown=True, mid=True)

class Refuse(Exception):
    pass

def walk_req(k, p, design, a, rules, need):
    e = design[k]
    bx, bz = e['bx'], e['bz']
    if rules['zknown'] and bx[1] <= e['zx']:
        bz = (max(bz[0], 1), bz[1])
    cells = {}   # token -> True if its last load was a Z-LOAD
    for it in p['items']:
        low = e['rx'] * bx[0] + e['rz'] * bz[0]
        if rules['mid'] and it['kind'] in ('test', 'load'):
            need(it['at'] - low)
        if it['kind'] == 'test':
            zt = z_test(it['text'])
            if zt is not None:
                tok, zero_truth = zt
                truth = not it['neg']
                if rules['ztest'] and cells.get(tok) and truth != zero_truth:
                    bz = (max(bz[0], 2), bz[1])
            elif '<' not in it['text']:
                r = S.x_test(it['text'], e['px'], bx, rules)
                if r is not None:
                    Sx, neg = r
                    bx = S.refine(bx, Sx, (not neg) ^ it['neg'])
                    if rules['zknown'] and bx[1] <= e['zx']:
                        bz = (max(bz[0], 1), bz[1])
        elif it['kind'] == 'load':
            tok = f"M{it['cap']}[{it['idx']}]"
            zl = (it['base'] == f"w{e['pb']}" and it['len'] == f"w{e['pl']}" and S.idx_off(it['idx'], e['pi']) == 0
                  and bx[1] <= e['zx'])
            cells[tok] = zl
        elif it['kind'] == 'store':
            if rules['zstore'] and (it['base'] != f"w{e['pdb']}" or it['len'] != f"w{e['pdl']}"):
                raise Refuse(f'label {k}: a store to base {it["base"]} length {it["len"]}, not the dst words')
        if bx[1] < bx[0] or bz[1] < bz[0]:
            return
    corners = [(X, Z) for X in bx for Z in bz]
    if p['kind'] == 'ret':
        for X, Z in corners:
            need(p['price'] - e['rx'] * X - e['rz'] * Z)
        return
    if p['kind'] != 'call':
        raise Refuse(f'label {k}: {p}')
    k2 = p['to']; e2 = design[k2]
    # X-CALL
    tok = p['words'].get(e2['px'])
    if tok and re.fullmatch(r'\d+', tok):
        v = int(tok)
        if not (e2['bx'][0] <= v <= e2['bx'][1]):
            raise Refuse(f'label {k} -> {k2}: x = {v} outside {e2["bx"]}')
        fx = lambda X, v=v: v
        # the callee assumes ZP (at the constant x') only if v <= zx'
        zp_region_ok = (v > e2['zx']) or (bx[1] <= e['zx'])
        never = v > e2['zx']
    else:
        c = S.x_off(tok, e['px']) if tok else None
        if c is None or c > 0 or -c > bx[0] or not (e2['bx'][0] - c <= bx[0] and bx[1] <= e2['bx'][1] - c):
            raise Refuse(f'label {k} -> {k2}: x is {tok} on {bx}, callee box {e2["bx"]}')
        fx = lambda X, c=c: X + c
        cx = -c
        zp_region_ok = min(bx[1], e2['zx'] + cx) <= e['zx']
        never = e2['zx'] + cx < bx[0]
    # Z-CALL (i)
    ti = p['words'].get(e2['pi'])
    ci = S.idx_off(ti, e['pi']) if ti else None
    same = all(p['words'].get(e2[w]) == f"w{e[w]}" for w in ('pl', 'pb', 'pdb', 'pdl'))
    ok_i = (zp_region_ok and same and ci is not None and 0 <= ci and ci + 1 <= max(1, bz[0])
            and e2['bz'][0] + ci <= bz[0] and bz[1] <= e2['bz'][1] + ci)
    if ok_i:
        fz = lambda Z, c=ci: Z - c
    elif never:
        fz = lambda Z, z0=e2['bz'][0]: z0
    else:
        raise Refuse(f'label {k} -> {k2}: Z-CALL: index {ti} (c={ci}) on {bz}, words same {same}, ZP region {zp_region_ok}, '
                     f'callee never assumes ZP {never}')
    for X, Z in corners:
        need(p['price'] + a[k2] + e2['rx'] * fx(X) + e2['rz'] * fz(Z) - e['rx'] * X - e['rz'] * Z)

def path_req(k, p, design, a, rules):
    best = [None]
    def need(v):
        best[0] = v if best[0] is None else max(best[0], v)
    walk_req(k, p, design, a, rules, need)
    return best[0]

def least_a(labels, design, rules=RULES, iters=500):
    a = {k: 0 for k in design}
    for _ in range(iters):
        changed = False
        for k in design:
            for p in labels[k]:
                try:
                    req = path_req(k, p, design, a, rules)
                except Refuse as e:
                    raise SystemExit(f'REFUSED {e}')
                if req is not None and req > a[k]:
                    a[k] = req; changed = True
        if not changed:
            return a
    raise SystemExit('no fixpoint: some loop is not paid for by its rates')

def failing(labels, design, a, rules):
    out = {}
    for k in sorted(design):
        for p in labels[k]:
            try:
                req = path_req(k, p, design, a, rules)
                if req is not None and req > a[k]:
                    out.setdefault(k, f'asks a >= {req}, has {a[k]} (to {p.get("to", "ret")})')
            except Refuse as e:
                out.setdefault(k, f'refused: {e}')
    return out

# ---------------------------------------------------------------- the design (an input)
def design_for(labels, rx, rz):
    """x is word 3 (nleft), word 1 (dsize) at label 0; the src cap is words 9 (base) and 10 (length), its index word 5; the dst
    cap words 7 and 8. zx: ZP always (ZBIG) in loop A, at 6 and in loop B's labels 9 to 13; only at x = 0 at 7 and 8 (both ends
    of loop A meet there); never at 4 (the zero was copied), 14 and 15 (after loop B). Label 4's box is x >= 1 (reached only
    from 3, where x >= 1), so that its call to 7 never asks for ZP."""
    D = {}
    for k in labels:
        D[k] = dict(px=3, pi=5, pl=10, pb=9, pdb=7, pdl=8, zx=ZBIG, rx=0, rz=rz, bx=FULL, bz=FULL)
    D[0] = dict(D[0], px=1, pi=None, rx=rx)
    for k in (1, 2, 3, 5):
        D[k] = dict(D[k], rx=rx, bx=(1, M64))
    D[4] = dict(D[4], zx=-1, bx=(1, M64))
    for k in (7, 8):
        D[k] = dict(D[k], zx=0)
    for k in (14, 15):
        D[k] = dict(D[k], zx=-1)
    D[15] = dict(D[15], rz=0)
    return D

# ---------------------------------------------------------------- run
def main():
    log2, log4 = sys.argv[1], sys.argv[2]
    main2, lab2 = S.parse(log2)
    main4, lab4 = S.parse(log4)
    last = max(p['to'] for k in lab2 for p in lab2[k] if p['kind'] == 'call')
    lab2 = {k: v for k, v in lab2.items() if k <= last}
    lab4 = {k: v for k, v in lab4.items() if k <= last}
    assert main2 == main4, 'the main code differs'
    named = same_program(lab2, lab4)
    print(f'the two logs: the same program; {named} tests print a named operand in v4 where v2 prints ?')
    print(f'main: price {main4["price"]}, {main4["n"]} words: ' + ' '.join(f'{j}:{v}' for j, v in sorted(main4["words"].items())))
    zts = sorted({(k, z_test(it['text'])) for k in lab4 for p in lab4[k] for it in p['items']
                  if it['kind'] == 'test' and z_test(it['text'])})
    print(f'Z-TEST shapes, by label: {zts}')
    other_named = sorted({(k, it['text']) for k in lab4 for p in lab4[k] for it in p['items']
                          if it['kind'] == 'test' and '<' in it['text'] and not z_test(it['text'])})
    print(f'named tests NOT of Z-TEST\'s shape: {len(other_named)} {other_named[:3]}')
    stores = sorted({(k, it['base'], it['len'], it['idx']) for k in lab4 for p in lab4[k] for it in p['items'] if it['kind'] == 'store'})
    print(f'stores (label, base, len, idx): {stores}')
    worst = lambda k, to: max(p['price'] for p in lab4[k] if p['kind'] == 'call' and p['to'] == to)
    tripA = worst(2, 3) + worst(3, 5) + worst(5, 2)
    tripB = worst(12, 13) + worst(13, 12)
    rz, rx = tripB, tripA - tripB
    print(f'rates: rz = loop B trip = {rz}; rx = loop A trip - loop B trip = {tripA} - {tripB} = {rx}')
    D = design_for(lab4, rx, rz)
    a = least_a(lab4, D)
    print('claims (label: x word, rx, x box, zx, rz, z box, least a):')
    for k in sorted(D):
        e = D[k]
        print(f'  {k}: x=w{e["px"]} rx={e["rx"]} {e["bx"]} zx={e["zx"]} rz={e["rz"]} {e["bz"]} a={a[k]}')
    A = main4['price'] + a[0] + rz   # Z = L + 1 at label 0
    print(f'word program: {main4["price"]} + {a[0]} + {rx} dsize + {rz} (L + 1) = {A} + {rx} dsize + {rz} L; '
          f'machine (+3): {A + 3} + {rx} dsize + {rz} L')
    f0 = failing(lab4, D, a, RULES)
    assert not f0, f0
    print(f'positive control: the rules accept the table: {not f0}')
    # exact prices (the v2 log's own runner) against the bound in L
    rows = []
    for ds in range(0, 12):
        for Ls in range(1, 24):
            for z in range(0, Ls):
                src = [65] * Ls
                src[z] = 0
                env = {j: S.tok_val(v, {}) for j, v in main2['words'].items() if j != 0}
                env = {j: v for j, v in env.items() if v is not None}
                env[1] = ds
                env[9], env[10] = 1000, Ls
                env[7], env[8] = 5000, max(ds, 1)
                price, how = S.run_exact(lab2, env, src)
                rows.append((ds, Ls, z, price, how, a[0] + rx * ds + rz * (z + 1)))
    over = [r for r in rows if r[3] > r[5]]
    print(f'exact runs from label 0 with a zero in src (dsize 0..11, Ls 1..23, every zero index L): {len(rows)}; '
          f'ends {sorted({r[4] for r in rows})}; over the bound in L: {len(over)}')
    slack = min(r[5] - r[3] for r in rows)
    tight = [r for r in rows if r[5] - r[3] == slack]
    print(f'least slack {slack}, at {len(tight)} runs, e.g. (dsize, Ls, L, price) {[(r[0], r[1], r[2], r[3]) for r in tight[:4]]}')
    print(f'largest exact / bound: {max(r[3] / r[5] for r in rows):.4f}')
    # row 1009's bound in Ls, its constant derived by strlcpy_claims.py's own rules and design on the v2 log (not typed)
    aL = S.least_a(lab2, S.design_for(lab2, rx, rz))
    oldA = main2['price'] + aL[0] + 3
    newA = A + 3
    print(f'row 1009\'s bound (StepsCheckL, derived again here): {oldA} + {rx} dsize + {rz} Ls; this one: {newA} + {rx} dsize + {rz} L')
    print(f'this one less row 1009\'s, on a run with Ls = L + k: {newA - oldA} - {rz} k; at k = 1 (the zero is the cap\'s last '
          f'cell): {newA - oldA - rz}; never above row 1009\'s (every k >= 1, as L < Ls): {newA - oldA - rz <= 0}')
    print(f'the least a, label by label, this table less row 1009\'s: '
          f'{ {k: a[k] - aL[k] for k in sorted(a)} }')
    o1 = sum(r[3] > a[0] + rx * r[0] + (rz - 1) * (r[2] + 1) for r in rows)
    o2 = sum(r[3] > a[0] + (rx - 1) * r[0] + rz * (r[2] + 1) for r in rows)
    o3 = sum(r[3] > a[0] - 1 + rx * r[0] + rz * (r[2] + 1) for r in rows)
    print(f'the same runs can fail: over a bound with {rz - 1} per L: {o1}; with {rx - 1} per dsize: {o2}; with a = {a[0] - 1}: {o3}')
    # the controls
    def mod(D0, ks, **kv):
        D1 = {k: dict(v) for k, v in D0.items()}
        for k in ks:
            D1[k].update(kv)
        return D1
    withz = [k for k in D if D[k]['rz'] == rz]
    back = max(((k, p['to']) for k in lab4 for p in lab4[k] if p['kind'] == 'call' and p['to'] <= k))
    loopB = sorted({back[1], back[0]})
    a6 = {k: (v - 1 if k in loopB else v) for k, v in a.items()}
    ctl = [
        ('ZX0', f'rz {rz} -> 0 at every label', failing(lab4, mod(D, list(D), rz=0), a, RULES)),
        ('ZX1', 'the rules without Z-TEST', failing(lab4, D, a, dict(RULES, ztest=False))),
        ('ZX2', 'the src base word is dst\'s (pb 9 -> 7) at every label', failing(lab4, mod(D, list(D), pb=7), a, RULES)),
        ('ZX3', 'the dst words are src\'s (pdb, pdl 7, 8 -> 9, 10) at every label', failing(lab4, mod(D, list(D), pdb=9, pdl=10), a, RULES)),
        ('ZX4', 'label 7 never assumes ZP (zx 0 -> -1)', failing(lab4, mod(D, [7], zx=-1), a, RULES)),
        ('ZX5', 'label 4\'s box is every x (x lo 1 -> 0)', failing(lab4, mod(D, [4], bx=FULL), a, RULES)),
        ('ZX6', f'the a of loop B\'s labels {loopB} one less each', failing(lab4, D, a6, RULES)),
        ('ZX7', f'rz {rz} -> {rz - 1} at labels {withz}', failing(lab4, mod(D, withz, rz=rz - 1), a, RULES)),
        ('ZX8', 'the rules without Z-KNOWN', failing(lab4, D, a, dict(RULES, zknown=False))),
    ]
    for cid, what, f in ctl:
        print(f'{cid} {what}: fails at {sorted(f)}')
    print('claims table for Lean (label: px, pi, pl, pb, pdb, pdl, zi, zx, a, rx, rz, x lo, x hi, z lo, z hi):')
    for k in sorted(D):
        e = D[k]
        print(f'  {k}: {e["px"]}, {0 if e["pi"] is None else e["pi"]}, {e["pl"]}, {e["pb"]}, {e["pdb"]}, {e["pdl"]}, '
              f'{"true" if e["pi"] is None else "false"}, {e["zx"]}, {a[k]}, {e["rx"]}, {e["rz"]}, '
              f'{e["bx"][0]}, {e["bx"][1]}, {e["bz"][0]}, {e["bz"][1]}')

if __name__ == '__main__':
    main()
