#!/usr/bin/env python3
"""STATUS-vir row 1012, ADDENDUM 1 to PREDICTIONS-STEPS-STRLCPY-Z (after bf-1264: ZX2 and ZX3 red, the kernel's lists not the
script's; bf-1265 printed them, and label 3's entry words). strlcpy_z_claims.py is pinned and not edited; this script imports it.

The gap. StepsCheckZ's entry gives each word ONE role, by an if-chain: the label, then x (px), the index (pi, unless zi), the src
length (pl), the src base (pb), the dst base (pdb), the dst length (pdl). A table that puts two roles on one word (ZX2: pb = pdb = 7;
ZX3: pdb, pdl = pb, pl) loses the later role. The script compared word NAMES, so it saw both. Here the model reads ROLES:
  - a word plays role r at a label only if r's position holds it and no earlier role in the chain takes that position;
  - Z-LOAD: the load's base word plays pb, its length word pl; Z-STORE: the store's words play pdb and pdl;
  - Z-CALL (i): each of the callee's pl, pb, pdb, pdl positions receives a caller word that plays that role at the caller.
Then (1) the corrected model must give bf-1265's lists for ZX2 and ZX3 and the pinned lists for the other seven and the table; and
(2) two controls that alias nothing, named here before they run: ZX2b, the src base word moved to word 4 (a word every call after
label 0 passes on unchanged, and no other role's), for Z-LOAD's base check; ZX3b, a unit control of Z-STORE on a made-up code of
one store, in StepsCheckZ alone (a store to a cap whose words play pdb and pdl is accepted; the same store to the src cap's words is
refused), because no table change moves only the dst words without also failing a call.
usage (from brownfield/): python3 -I -B probes/steps2/strlcpy_z_claims_add1.py logs/bf-1229.log logs/bf-1257.log
"""
import re, sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strlcpy_z_claims as Z
import strlcpy_claims as S

ORDER = ('px', 'pi', 'pl', 'pb', 'pdb', 'pdl')

def role_pos(e):
    """position -> the one role it plays at this label, by the entry's if-chain (the label word 0 first)"""
    taken = {0: 'label'}
    for r in ORDER:
        if r == 'pi' and e['pi'] is None:
            continue
        p = e[r]
        if p not in taken:
            taken[p] = r
    return taken

def plays(e, tok, r):
    """the printed word tok (wN, N an entry word, unchanged) plays role r at this label"""
    m = re.fullmatch(r'w(\d+)', tok or '')
    return bool(m) and role_pos(e).get(int(m.group(1))) == r

def walk_req(k, p, design, a, rules, need):
    e = design[k]
    bx, bz = e['bx'], e['bz']
    if rules['zknown'] and bx[1] <= e['zx']:
        bz = (max(bz[0], 1), bz[1])
    cells = {}
    for it in p['items']:
        low = e['rx'] * bx[0] + e['rz'] * bz[0]
        if rules['mid'] and it['kind'] in ('test', 'load'):
            need(it['at'] - low)
        if it['kind'] == 'test':
            zt = Z.z_test(it['text'])
            if zt is not None:
                tok, zero_truth = zt
                if rules['ztest'] and cells.get(tok) and (not it['neg']) != zero_truth:
                    bz = (max(bz[0], 2), bz[1])
            elif '<' not in it['text']:
                r = S.x_test(it['text'], e['px'], bx, rules)
                if r is not None:
                    Sx, neg = r
                    bx = S.refine(bx, Sx, (not neg) ^ it['neg'])
                    if rules['zknown'] and bx[1] <= e['zx']:
                        bz = (max(bz[0], 1), bz[1])
        elif it['kind'] == 'load':
            cells[f"M{it['cap']}[{it['idx']}]"] = (plays(e, it['base'], 'pb') and plays(e, it['len'], 'pl')
                                                   and S.idx_off(it['idx'], e['pi']) == 0 and bx[1] <= e['zx'])
        elif it['kind'] == 'store':
            if rules['zstore'] and not (plays(e, it['base'], 'pdb') and plays(e, it['len'], 'pdl')):
                raise Z.Refuse(f'label {k}: a store whose words do not play the dst roles')
        if bx[1] < bx[0] or bz[1] < bz[0]:
            return
    corners = [(X, Zv) for X in bx for Zv in bz]
    if p['kind'] == 'ret':
        for X, Zv in corners:
            need(p['price'] - e['rx'] * X - e['rz'] * Zv)
        return
    k2 = p['to']; e2 = design[k2]
    tok = p['words'].get(e2['px'])
    if tok and re.fullmatch(r'\d+', tok):
        v = int(tok)
        if not (e2['bx'][0] <= v <= e2['bx'][1]):
            raise Z.Refuse(f'label {k} -> {k2}: x')
        fx = lambda X, v=v: v
        zp_region_ok = (v > e2['zx']) or (bx[1] <= e['zx'])
        never = v > e2['zx']
    else:
        c = S.x_off(tok, e['px']) if tok else None
        if c is None or c > 0 or -c > bx[0] or not (e2['bx'][0] - c <= bx[0] and bx[1] <= e2['bx'][1] - c):
            raise Z.Refuse(f'label {k} -> {k2}: x')
        fx = lambda X, c=c: X + c
        zp_region_ok = min(bx[1], e2['zx'] - c) <= e['zx']
        never = e2['zx'] - c < bx[0]
    ti = p['words'].get(e2['pi'])
    ci = S.idx_off(ti, e['pi']) if ti else None
    same = all(plays(e, p['words'].get(e2[w]), w) for w in ('pl', 'pb', 'pdb', 'pdl'))
    ok_i = (zp_region_ok and same and ci is not None and 0 <= ci and ci + 1 <= max(1, bz[0])
            and e2['bz'][0] + ci <= bz[0] and bz[1] <= e2['bz'][1] + ci)
    if ok_i:
        fz = lambda Zv, c=ci: Zv - c
    elif never:
        fz = lambda Zv, z0=e2['bz'][0]: z0
    else:
        raise Z.Refuse(f'label {k} -> {k2}: Z-CALL')
    for X, Zv in corners:
        need(p['price'] + a[k2] + e2['rx'] * fx(X) + e2['rz'] * fz(Zv) - e['rx'] * X - e['rz'] * Zv)

def main():
    with contextlib.redirect_stdout(io.StringIO()):
        main2, lab2 = S.parse(sys.argv[1])
        main4, lab4 = S.parse(sys.argv[2])
    last = max(p['to'] for k in lab4 for p in lab4[k] if p['kind'] == 'call')
    lab4 = {k: v for k, v in lab4.items() if k <= last}
    worst = lambda k, to: max(p['price'] for p in lab4[k] if p['kind'] == 'call' and p['to'] == to)
    rz = worst(12, 13) + worst(13, 12); rx = worst(2, 3) + worst(3, 5) + worst(5, 2) - rz
    D = Z.design_for(lab4, rx, rz)
    a = Z.least_a(lab4, D)                       # the pinned table (the pinned model)
    Z.walk_req = walk_req                        # the role model, for every check below
    a2 = Z.least_a(lab4, D)
    print(f'the role model\'s least table equals the pinned one: {a2 == a}')
    R = Z.RULES
    def mod(D0, ks, **kv):
        D1 = {k: dict(v) for k, v in D0.items()}
        for k in ks:
            D1[k].update(kv)
        return D1
    loopB = [12, 13]
    a6 = {k: (v - 1 if k in loopB else v) for k, v in a.items()}
    withz = [k for k in D if D[k]['rz'] == rz]
    runs = [
        ('table', D, a, R), ('ZX0', Z and mod(D, list(D), rz=0), a, R), ('ZX1', D, a, dict(R, ztest=False)),
        ('ZX2', mod(D, list(D), pb=7), a, R), ('ZX3', mod(D, list(D), pdb=9, pdl=10), a, R), ('ZX4', mod(D, [7], zx=-1), a, R),
        ('ZX5', mod(D, [4], bx=Z.FULL), a, R), ('ZX6', D, a6, R), ('ZX7', mod(D, withz, rz=rz - 1), a, R),
        ('ZX8', D, a, dict(R, zknown=False)),
        ('ZX2b', mod(D, list(D), pb=4), a, R),
    ]
    for name, Dx, ax, rx_ in runs:
        print(f'{name} (role model) fails at {sorted(Z.failing(lab4, Dx, ax, rx_))}')
    print('ZX2b: the src base word moved from 9 to 4 at every label (pb 9 -> 4); word 4 plays no other role')

if __name__ == '__main__':
    main()
