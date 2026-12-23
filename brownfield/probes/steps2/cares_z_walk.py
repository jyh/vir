#!/usr/bin/env python3
"""STATUS-vir row 1024, first act (PRICE-STEPS-Z-K.md, "Wrong if"): a MODEL run of strlcpy_z_claims.py's walk (StepsCheckZ's rules,
row 1012) over the printer log of c-ares's hardened count (logs/bf-1280.log, CaresPaths.lean, the log cares_claims.py reads), with a
design for c-ares, to see the page's three items fire. No Lean is run; nothing here is a claim about the Lean checker beyond the
model's reading of it.

The walk is strlcpy_z_claims.py's `walk_req` (Z-LOAD, Z-TEST, Z-STORE, Z-CALL (i) and (ii), Z-KNOWN, X-CALL, CHECK; its helpers
imported from strlcpy_claims.py as it imports them), COPIED here with three switches, one per item of the page:
  let_k  (item 1) off = chkZ: a path with a let-block (LET{ … }) or ending in a FAULT leaf is refused (StepsCheckZ.lean:271-275:
         a letE whose first part is not a return is `false`; no negative-index load arm). On = StepsCheckK's chkLet/negIdx: the
         let-block's items are walked (its price checks are CHECK's at LET{ and at its return }), a FAULT path ends at its load.
  zoff   (item 2) off = chkZ's `ldZ`: a load is a Z-LOAD only at the index itself (offset 0). On: at an offset c >= 0 of the claim's
         index, and a Z-TEST on that cell says Z >= c + 2 where the box already has Z >= c + 1 (the cells before it are not 0).
  nodst  (item 3) off = chkZ's ZP: a claim names dst words (pdb, pdl), Z-CALL (i) needs the callee's dst words to be the caller's,
         and the start reads them from MAIN's words. On: no dst words; Z-CALL (i) compares the src words only; every store refused.
c-ares's design (an INPUT, typed; the walk checks it): x is word 5 (MAIN passes 0, as cares_claims.py's px), rx = 0, full x box;
the index word 2 (label 0: none, D-ZERO), name's base 3 and length 4; no dst. ZP is assumed (zx = every x) on the loop's labels and
at label 0, never (zx = -1, rz = 0) on the tail. The loop labels, label 0 and the tail are DERIVED from the call graph (a loop label
reaches itself); the z boxes' low ends are the design: 2 where a call advances the index by 1 (Z-CALL (i): c + 1 <= z low), 3 at
the label whose callee is entered after an advance and itself advances (the double advance), 2 at the labels that call those.
rz is DERIVED: the least rate with a fixpoint, by a binary search, with all three switches on.
usage (from brownfield/): python3 -I -B probes/steps2/cares_z_walk.py logs/bf-1280.log"""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strlcpy_claims as S        # ITEM, idx_off, x_off, x_test, refine, M64, FULL
import strlcpy_z_claims as Z      # z_test, ZBIG, Refuse

M64, FULL, ZBIG, Refuse = S.M64, S.FULL, Z.ZBIG, Z.Refuse


# ---------------------------------------------------------------- the log (CaresPaths.lean's printer: loads, let-blocks, FAULT leaves)
def items_of(s):
    out = []
    for t in [t.strip() for t in s.strip().split(' ; ')] if s.strip() else []:
        m = re.fullmatch(r'LET\{@(\d+)', t)
        if m:
            out.append(dict(kind='let', at=int(m.group(1)))); continue
        m = re.fullmatch(r'\}@(\d+)', t)
        if m:
            out.append(dict(kind='endlet', at=int(m.group(1)))); continue
        m = re.fullmatch(r'(NOT )?(<.*>)@(\d+)', t)
        if m:
            out.append(dict(kind='test', neg=bool(m.group(1)), text=m.group(2), at=int(m.group(3)))); continue
        m = S.ITEM.match(t)
        assert m, t
        if m.group(3):
            out.append(dict(kind=m.group(3).lower(), cap=int(m.group(4)), idx=m.group(5), base=m.group(6), len=m.group(7),
                            at=int(m.group(8))))
        else:
            out.append(dict(kind='test', neg=bool(m.group(1)), text=m.group(2), at=int(m.group(8))))
    return out


def words_of(s):
    """'0:1 1:<VIRL2.MOp.chk … w1, 1> 2:w2' -> {0: '1', 1: '<…>', 2: 'w2'}: a word starts at a space followed by 'N:'"""
    out = {}
    for x in re.split(r' (?=\d+:)', s.strip()) if s.strip() else []:
        j, v = x.split(':', 1)
        out[int(j)] = v
    return out


def parse(path):
    lines = open(path, encoding='utf-8').read().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith('table length'))
    m = re.search(r'MAIN: price (\d+) f=(\S+) words\((\d+)\) ?(.*)$', lines[start])
    main = dict(price=int(m.group(1)), n=int(m.group(3)), words=words_of(m.group(4)))
    labels, cur, i = {}, None, start + 1
    while i < len(lines) and lines[i].strip():
        ln = lines[i]
        if ln.startswith('LABEL '):
            cur = int(ln.split()[1]); labels[cur] = []
        elif re.match(r'  (RET|FAULT) price', ln):
            m = re.match(r'  (RET|FAULT) price (\d+) \| ?(.*)$', ln)
            labels[cur].append(dict(kind=m.group(1).lower(), price=int(m.group(2)), items=items_of(m.group(3)), words={}))
        elif ln.startswith('  CALL') or ln.startswith('  NON-TAIL'):
            m = re.match(r'  (NON-TAIL \(depth \d+\) )?CALL f=(\S+) to (\S+) price (\d+) \| ?(.*)$', ln)
            w = re.match(r'\s+words\((\d+)\) ?(.*)$', lines[i + 1]); i += 1
            labels[cur].append(dict(kind='call', nontail=bool(m.group(1)), to=int(m.group(3)), price=int(m.group(4)),
                                    items=items_of(m.group(5)), n=int(w.group(1)),
                                    words=words_of(w.group(2))))
        elif ln.strip().startswith(('REFUSED', 'DEAD')):
            labels[cur].append(dict(kind='refused', text=ln.strip(), items=[]))
        else:
            raise SystemExit(f'unparsed line {i + 1}: {ln[:100]}')
        i += 1
    return main, labels


# ---------------------------------------------------------------- the walk: strlcpy_z_claims.walk_req with the three switches
RULES = dict(xtest_off=True, ztest=True, zstore=True, zknown=True, mid=True, let_k=True, zoff=True, nodst=True)


def walk_req(k, p, design, a, rules, need):
    e = design[k]
    if p['kind'] == 'refused':
        raise Refuse(f'label {k}: the printer refused a path: {p["text"][:80]}')
    if p['kind'] == 'fault' and not rules['let_k']:
        raise Refuse(f'label {k}: ITEM 1: a FAULT leaf (chkZ has no negative-index load arm)')
    if p.get('nontail'):
        raise Refuse(f'label {k}: a non-tail call')
    bx, bz = e['bx'], e['bz']
    if rules['zknown'] and bx[1] <= e['zx']:
        bz = (max(bz[0], 1), bz[1])
    cells = {}   # token -> the Z-LOAD's offset c, or None
    for it in p['items']:
        low = e['rx'] * bx[0] + e['rz'] * bz[0]
        if it['kind'] in ('let', 'endlet'):
            if not rules['let_k']:
                raise Refuse(f'label {k}: ITEM 1: a let-block whose first part is not a return (chkZ refuses it)')
            if rules['mid']:
                need(it['at'] - low)
            continue
        if rules['mid'] and it['kind'] in ('test', 'load'):
            need(it['at'] - low)
        if it['kind'] == 'test':
            zt = Z.z_test(it['text'])
            if zt is not None:
                tok, zero_truth = zt
                truth = not it['neg']
                c = cells.get(tok)
                # row 1030 (bf-1334, bf-1336): the checker's ldZ asks Z >= c + 1 only for c >= 1 (c = 0: nothing); this asked it at
                # every c, stricter than the checker, so A1's CZ3 was predicted [1] where the checker gives [].
                if rules['ztest'] and c is not None and truth != zero_truth and (c == 0 or bz[0] >= c + 1):
                    bz = (max(bz[0], c + 2), bz[1])
            elif '<' not in it['text']:
                r = S.x_test(it['text'], e['px'], bx, rules)
                if r is not None:
                    Sx, neg = r
                    bx = S.refine(bx, Sx, (not neg) ^ it['neg'])
                    if rules['zknown'] and bx[1] <= e['zx']:
                        bz = (max(bz[0], 1), bz[1])
        elif it['kind'] == 'load':
            tok = f"M{it['cap']}[{it['idx']}]"
            c = S.idx_off(it['idx'], e['pi'])
            zl = (it['base'] == f"w{e['pb']}" and it['len'] == f"w{e['pl']}" and c is not None
                  and (c == 0 or (rules['zoff'] and c > 0)) and bx[1] <= e['zx'])
            cells[tok] = c if zl else None
        elif it['kind'] == 'store':
            if rules['nodst'] or it['base'] != f"w{e['pdb']}" or it['len'] != f"w{e['pdl']}":
                raise Refuse(f'label {k}: a store to base {it["base"]} length {it["len"]}')
        if bx[1] < bx[0] or bz[1] < bz[0]:
            return
    corners = [(X, Zv) for X in bx for Zv in bz]
    if p['kind'] == 'fault':
        return
    if p['kind'] == 'ret':
        for X, Zv in corners:
            need(p['price'] - e['rx'] * X - e['rz'] * Zv)
        return
    k2 = p['to']; e2 = design[k2]
    tok = p['words'].get(e2['px'])
    if tok and re.fullmatch(r'\d+', tok):
        v = int(tok)
        if not (e2['bx'][0] <= v <= e2['bx'][1]):
            raise Refuse(f'label {k} -> {k2}: x = {v} outside {e2["bx"]}')
        fx = lambda X, v=v: v
        zp_region_ok = (v > e2['zx']) or (bx[1] <= e['zx'])
        never = v > e2['zx']
    else:
        c = S.x_off(tok, e['px']) if tok else None
        if c is None or c > 0 or -c > bx[0] or not (e2['bx'][0] - c <= bx[0] and bx[1] <= e2['bx'][1] - c):
            raise Refuse(f'label {k} -> {k2}: x is {tok} on {bx}, callee box {e2["bx"]}')
        fx = lambda X, c=c: X + c
        zp_region_ok = min(bx[1], e2['zx'] - c) <= e['zx']
        never = e2['zx'] - c < bx[0]
    ti = p['words'].get(e2['pi'])
    ci = S.idx_off(ti, e['pi']) if ti else None
    same_src = all(p['words'].get(e2[w]) == f"w{e[w]}" for w in ('pl', 'pb'))
    same_dst = rules['nodst'] or all(e[w] is not None and p['words'].get(e2[w]) == f"w{e[w]}" for w in ('pdb', 'pdl'))
    fits = ci is not None and 0 <= ci and ci + 1 <= max(1, bz[0]) and e2['bz'][0] + ci <= bz[0] and bz[1] <= e2['bz'][1] + ci
    if zp_region_ok and same_src and same_dst and fits:
        fz = lambda Zv, c=ci: Zv - c
    elif never:
        fz = lambda Zv, z0=e2['bz'][0]: z0
    elif zp_region_ok and same_src and fits and not same_dst:
        raise Refuse(f'label {k} -> {k2}: ITEM 3: Z-CALL (i) needs the dst words, and the count has none')
    elif zp_region_ok and same_src and ci is not None and not fits:
        raise Refuse(f'label {k} -> {k2}: Z-CALL (i): index +{ci} on the z box {bz[0]}.., callee box {e2["bz"][0]}.. '
                     f'(needs z low >= {max(ci + 1, e2["bz"][0] + ci)})')
    else:
        raise Refuse(f'label {k} -> {k2}: Z-CALL: index {ti} (c={ci}), src words same {same_src}, ZP region {zp_region_ok}')
    for X, Zv in corners:
        need(p['price'] + a[k2] + e2['rx'] * fx(X) + e2['rz'] * fz(Zv) - e['rx'] * X - e['rz'] * Zv)


def path_req(k, p, design, a, rules):
    best = [None]
    def need(v):
        best[0] = v if best[0] is None else max(best[0], v)
    walk_req(k, p, design, a, rules, need)
    return best[0]


def least_a(labels, design, rules, iters=400):
    """the least a with a fixpoint, or None (some loop not paid for, or a path refused)"""
    a = {k: 0 for k in design}
    for _ in range(iters):
        changed = False
        for k in design:
            for p in labels[k]:
                try:
                    req = path_req(k, p, design, a, rules)
                except Refuse:
                    return None
                if req is not None and req > a[k]:
                    a[k] = req; changed = True
        if not changed:
            return a
    return None


def failing(labels, design, a, rules):
    out = {}
    for k in sorted(design):
        for j, p in enumerate(labels[k]):
            try:
                req = path_req(k, p, design, a, rules)
                if req is not None and req > a[k]:
                    out.setdefault(k, []).append(f'path {j}: asks a >= {req}, has {a[k]}')
            except Refuse as ex:
                out.setdefault(k, []).append(f'path {j}: {ex}')
    return out


# ---------------------------------------------------------------- the design
def graph(labels):
    return {k: sorted({p['to'] for p in labels[k] if p['kind'] == 'call'}) for k in labels}


def reach(G, s):
    seen, todo = set(), [s]
    while todo:
        u = todo.pop()
        for v in G.get(u, []):
            if v not in seen:
                seen.add(v); todo.append(v)
    return seen


def design_for(labels, rz, zlow):
    G = graph(labels)
    loop = sorted(k for k in labels if k in reach(G, k))
    D = {}
    for k in labels:
        D[k] = dict(px=5, pi=2, pl=4, pb=3, pdb=None, pdl=None, zx=ZBIG, rx=0, rz=rz, bx=FULL, bz=(zlow.get(k, 0), M64))
        if k != 0 and k not in loop:
            D[k] = dict(D[k], zx=-1, rz=0)
    D[0] = dict(D[0], pi=None)
    return D, loop


def zlows(labels, D):
    """the z boxes' low ends, from the calls' index offsets: a label that advances the index by c >= 1 at a call into the loop
    needs z low >= c + 1 there and >= the callee's low + c; propagated backwards through offset-0 calls until stable. A label's
    own Z-TEST at offset 0 gives it 2 on the path that continues (counted by the walk, not here: the low is the ENTRY's)."""
    low = {k: 0 for k in labels}
    for _ in range(50):
        ch = False
        for k in labels:
            if D[k]['zx'] != ZBIG or k == 0:
                continue
            for p in labels[k]:
                if p['kind'] != 'call' or D[p['to']]['zx'] != ZBIG:
                    continue
                ci = S.idx_off(p['words'].get(2), D[k]['pi'])
                if ci is None:
                    continue
                n = max(ci + 1 if ci >= 1 else 0, low[p['to']] + ci)
                tested = any(it['kind'] == 'test' and Z.z_test(it['text']) and not it['neg'] != Z.z_test(it['text'])[1]
                             for it in p['items'])
                if tested:
                    continue   # the path's own test gives what it needs (the walk checks it)
                if n > low[k]:
                    low[k] = n; ch = True
        if not ch:
            return low
    raise SystemExit('z lows: no fixpoint')


# ---------------------------------------------------------------- run
def main():
    main_, labels = parse(sys.argv[1])
    last = max(p['to'] for k in labels for p in labels[k] if p['kind'] == 'call')
    dropped = sorted(k for k in labels if k > last)
    labels = {k: v for k, v in labels.items() if k <= last}
    npaths = sum(len(v) for v in labels.values())
    print(f'cares_z_walk.py on {os.path.basename(sys.argv[1])}: labels 0..{last} ({len(dropped)} later labels dropped: the '
          f'dispatcher\'s last arm), {npaths} paths')
    print(f'main: price {main_["price"]}, {main_["n"]} words: ' + ' '.join(f'{j}:{v}' for j, v in sorted(main_['words'].items())))
    lets = sorted({k for k in labels for p in labels[k] for it in p['items'] if it['kind'] == 'let'})
    faults = sorted({k for k in labels for p in labels[k] if p['kind'] == 'fault'})
    print(f'let-blocks at labels {lets}; FAULT leaves at labels {faults}')
    loads = sorted({(k, it['idx'], it['base'], it['len']) for k in labels for p in labels[k] for it in p['items']
                    if it['kind'] == 'load'})
    print(f'loads (label, idx, base, len): {loads}')
    zts = sorted({(k, Z.z_test(it['text'])) for k in labels for p in labels[k] for it in p['items']
                  if it['kind'] == 'test' and Z.z_test(it['text'])})
    print(f'Z-TEST shapes, by label: {zts}')
    stores = [(k, it['base']) for k in labels for p in labels[k] for it in p['items'] if it['kind'] == 'store']
    print(f'stores: {stores}')
    D0, loop = design_for(labels, 0, {})
    zl = zlows(labels, D0)
    print(f'the loop (labels that reach themselves): {loop}; the tail: {sorted(k for k in labels if k and k not in loop)}')
    print(f'z boxes\' low ends (entry), from the calls\' index offsets: { {k: v for k, v in zl.items() if v} }')
    lo, hi = 0, 20000
    if least_a(labels, design_for(labels, hi, zl)[0], RULES) is None:
        raise SystemExit(f'REFUSED: no fixpoint at rz = {hi} with all three switches on: '
                         f'{failing(labels, design_for(labels, hi, zl)[0], {k: 0 for k in labels}, RULES)}')
    while lo < hi:
        mid = (lo + hi) // 2
        if least_a(labels, design_for(labels, mid, zl)[0], RULES) is None:
            lo = mid + 1
        else:
            hi = mid
    rz = lo
    D = design_for(labels, rz, zl)[0]
    a = least_a(labels, D, RULES)
    print(f'rz = {rz}: the least rate with a fixpoint (rz - 1 has none: {least_a(labels, design_for(labels, rz - 1, zl)[0], RULES) is None})')
    print('claims (label: zx, rz, z box, least a):')
    for k in sorted(D):
        e = D[k]
        print(f'  {k}: zx={"every x" if e["zx"] == ZBIG else e["zx"]} rz={e["rz"]} z>={e["bz"][0]} a={a[k]}')
    A = main_['price'] + a[0] + rz
    print(f'word program, with Z = z + 1 at label 0 (index 0): {main_["price"]} + {a[0]} + {rz} (z + 1) = {A} + {rz} z')
    assert not failing(labels, D, a, RULES)
    print('positive control: all three switches on, the table is accepted')
    print('THE ITEMS FIRE (the same table, a switch off at a time, then all off = chkZ as written):')
    runs = [('item 1 off (let_k: chkZ\'s letE arm, no FAULT arm)', dict(RULES, let_k=False)),
            ('item 2 off (zoff: Z-LOAD at the index only)', dict(RULES, zoff=False)),
            ('item 3 off (nodst: dst words required)', dict(RULES, nodst=False)),
            ('all three off (StepsCheckZ as written)', dict(RULES, let_k=False, zoff=False, nodst=False))]
    for what, r in runs:
        f = failing(labels, D, a, r)
        print(f'  {what}: refuses at labels {sorted(f)}')
        for k in sorted(f):
            for line in sorted(set(f[k]))[:3]:
                print(f'    {k} {line}')
    print(f'item 3 at the start: MAIN passes {main_["n"]} words, {sum(1 for v in main_["words"].values() if v.startswith("w"))} of them '
          f'capability words ({", ".join(v for v in main_["words"].values() if v.startswith("w"))}): one capability, no dst pair for startZ')
    # what item 2 is for: the double advance
    d2 = [(k, p['to'], S.idx_off(p['words'].get(2), D[k]['pi'])) for k in loop for p in labels[k]
          if p['kind'] == 'call' and p['to'] in loop and (S.idx_off(p['words'].get(2), D[k]['pi']) or 0) > 0]
    print(f'calls in the loop that advance the index (label, callee, c): {d2}')
    # the bound in z against exact prices: cares_claims.py's own runner and inputs (its C5), imported, not copied
    import cares_claims as K
    mainp, klab, rt = K.parse_log(sys.argv[1])
    assert rt[0] == rt[1], 'cares_claims.py\'s parser does not read the log back'
    klab = {k: klab[k] for k in range(last + 1)}
    kA = None
    for ln in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cares_claims.out'), encoding='utf-8'):
        m = re.match(r'BOUND (\d+) \+ (\d+) \+ (\d+) \* Ln = (\d+) \+ (\d+) \* Ln$', ln.strip())
        if m:
            kA, kr = int(m.group(4)), int(m.group(5))
    rows, nozero = [], 0
    for frm in K.c5_inputs():
        zs = [i for i, c in enumerate(frm) if c % 256 == 0]
        if not zs:
            nozero += 1
            continue
        z = zs[0]
        price, how, trail = K.run_conc(klab, mainp, frm, 1)   # word 1 (the count): it names the end, never the price
        rows.append((frm, z, price, how, A + rz * z, kA + kr * len(frm), K.c_model(frm)))
    over = [r for r in rows if r[2] > r[4]]
    print(f'exact runs (cares_claims.py\'s C5 inputs and runner): {len(rows)} with a cell of low byte 0 (z the first such index; '
          f'{nozero} with none are outside the bound\'s premise); ends {sorted({r[3].split()[0] for r in rows})}; the runner and '
          f'the C model agree on {sum(r[3] == r[6] for r in rows)} of {len(rows)}; over the bound in z: {len(over)}')
    slack = min(r[4] - r[2] for r in rows)
    tight = [r for r in rows if r[4] - r[2] == slack]
    print(f'least slack {slack}, at {len(tight)} runs, e.g. (Ln, z, price) {[(len(r[0]), r[1], r[2]) for r in tight[:4]]}; '
          f'largest exact / bound in z: {max(r[2] / r[4] for r in rows):.4f}')
    print(f'against row 1020\'s bound in Ln (cares_claims.out\'s BOUND, {kA} + {kr} Ln): the bound in z is at most it on '
          f'{sum(r[4] <= r[5] for r in rows)} of {len(rows)} runs; with z <= Ln - 1, {A} + {rz} z <= {A - rz} + {rz} Ln, '
          f'{kA - (A - rz)} below it at z = Ln - 1 (rates equal: {rz == kr})')
    o1 = sum(r[2] > A + (rz - 1) * r[1] for r in rows)
    o2 = sum(r[2] > A - 1 + rz * r[1] for r in rows)
    print(f'the same runs can fail: over a bound with {rz - 1} per z: {o1}; with the constant {A - 1}: {o2}')


if __name__ == '__main__':
    main()
