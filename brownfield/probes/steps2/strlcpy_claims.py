#!/usr/bin/env python3
"""STATUS-vir row 1009 (PREDICTIONS-STEPS-STRLCPY). From the log of probes/steps2/StrlcpyPaths.lean (second version: tests carry
their price, loads and stores are printed), derive
  1. each label's paths: items (tests, loads, stores) with their prices, the call or return, the callee's words;
  2. the EXACT word-level price from label 0 for given (dsize, the src cells, Ls, Ld), by running the paths (a load or store outside
     its cap faults: the run ends there);
  3. the two loops' prices (a trip's worst path), read off the cycles 2 -> 3 -> 5 -> 2 and 12 -> 13 -> 12;
  4. the least `a` of every label's claim for a GIVEN design, by the rules of the checker this row pins (StepsCheckL): a claim is
     a + rx * x + rd * d on a box, x a word of the argument, d = toNat (len - idx) for an index word and its cap's length word;
  5. the controls: which labels fail when the table or the rules change, with the a of 4 kept.
The rule model is the checker's arms EXACTLY (row 996's read, F3), each arm named where it is used:
  X-MOP   x follows a 64-bit add or sub of a constant (a mop), never a checked AOp (`*`), never a 32-bit form;
  X-TEST  x is read by a 64-bit eq test with any offset (word + c = k), and by ule/ult tests with offset 0 (word first or second);
  X-CALL  a callee's x is the caller's x minus c (0 <= c <= its low end), or a constant;
  D-IDX   the index word follows a checked AOp add or sub of a constant (`*`), and is unchanged (`wI`); a mop on it is unknown;
  D-LOAD  a load whose cap length word is the claim's length word, at index idx + c with c >= 0, refines d >= c + 1 (else it faults);
  D-CALL  a callee's d is the caller's d minus c (callee index = idx + c, 0 <= c <= d's low end; callee length word = the same);
  D-ZERO  a claim may have no index word: d = toNat len (the index taken as 0); then a constant index k reads as idx + k (label 0
          sets the index to 0 for its callees);
  (no ANY: StepsCheck2's "a claim with rate 0 over the whole range takes any word" is NOT an arm here; the script can turn it
          on only to show that the least table does not change);
  CHECK   at every test and load the price so far is at most the claim at the LOW corner of the box before it (chk2's check),
          and a return or a call fits at the four corners of the box at its end.
Nothing here is typed from the code: prices, tests, loads and words come from the log.
usage (from brownfield/): python3 -B probes/steps2/strlcpy_claims.py logs/bf-1229.log
"""
import re, sys

M64 = 2 ** 64
FULL = (0, M64)

# ---------------------------------------------------------------- parse
ITEM = re.compile(r'^(NOT )?(\[.*\]|\{(LOAD|STORE) c(\d+) idx=(\S+) base=(\S+) len=(\S+)\})@(\d+)$')

def parse(path):
    lines = open(path, encoding='utf-8').read().splitlines()
    main, labels, cur = None, {}, None
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('table length'):
            m = re.search(r'MAIN: price (\d+) f=(\S+) words\((\d+)\) (.*)$', ln)
            ws = {}
            for item in m.group(4).split():
                j, v = item.split(':', 1); ws[int(j)] = v
            main = dict(price=int(m.group(1)), n=int(m.group(3)), words=ws)
        elif ln.startswith('LABEL '):
            cur = int(ln.split()[1]); labels[cur] = []
        elif ln.startswith('  RET price'):
            m = re.match(r'  RET price (\d+) \| ?(.*)$', ln)
            labels[cur].append(dict(kind='ret', price=int(m.group(1)), items=items_of(m.group(2)), words={}))
        elif ln.startswith('  CALL'):
            m = re.match(r'  CALL f=(\S+) to (\S+) price (\d+) \| ?(.*)$', ln)
            w = re.match(r'\s+words\((\d+)\) ?(.*)$', lines[i + 1]); i += 1
            words = {}
            for item in w.group(2).split():
                j, v = item.split(':', 1); words[int(j)] = v
            labels[cur].append(dict(kind='call', to=int(m.group(2)), price=int(m.group(3)), items=items_of(m.group(4)),
                                    words=words, n=int(w.group(1))))
        elif ln.strip().startswith(('REFUSED', 'DEAD')):
            labels[cur].append(dict(kind='refused', text=ln.strip()))
        i += 1
    return main, labels

def items_of(s):
    out = []
    for t in [t.strip() for t in s.strip().split(' ; ')] if s.strip() else []:
        m = ITEM.match(t)
        assert m, t
        if m.group(3):
            out.append(dict(kind=m.group(3).lower(), cap=int(m.group(4)), idx=m.group(5), base=m.group(6), len=m.group(7),
                            at=int(m.group(8))))
        else:
            out.append(dict(kind='test', neg=bool(m.group(1)), text=m.group(2), at=int(m.group(8))))
    # labels of the dispatcher that do not exist all print the dispatcher's last arm; they are dropped below
    return out

def test_parts(text):
    """'[a op b]' or '[!(a op b)]' -> (negated?, a, op, width or None, b). AOp tests are '[a == b]' (width None)."""
    s = text[1:-1]; neg = False
    if s.startswith('!(') and s.endswith(')'):
        neg = True; s = s[2:-1]
    a, op, b = s.split(' ')
    if op == '==':
        return neg, a, 'aeq', None, b
    opn = op.replace('VIRL2.Cmp.', '').replace('.VIRL2.Width.', '.')
    base, _, width = opn.partition('.')
    return neg, a, base, width, b

TOK = re.compile(r'w(\d+)([+-]\d+)?(\*)?')

# ---------------------------------------------------------------- 2. concrete runs
def tok_val(tok, env):
    """a printed word -> its value (an Int for a checked `*` form, a word mod 2^64 otherwise); None if unknown"""
    m = TOK.fullmatch(tok)
    if m:
        v = env.get(int(m.group(1)))
        if v is None:
            return None
        c = int(m.group(2) or 0)
        return (v + c) if m.group(3) else (v + c) % M64
    if re.fullmatch(r'-?\d+', tok):
        return int(tok) % M64
    return None

def s64(v):
    return v - M64 if v >= 2 ** 63 else v

def run_exact(labels, env0, src):
    """the price from label 0 with the words env0 (word -> value) and src (the src cells, a list of 0..255): every test is
    decided; '?' is the cell loaded last from the src cap. A load or store outside [0, len) ends the run (a fault)."""
    k, env, total = 0, dict(env0), 0
    for _ in range(10 ** 6):
        taken = None
        for p in labels[k]:
            # the paths share prefixes: walk this one in order; the run takes it if every test holds, and faults at the first
            # load or store outside its cap that it reaches with every test before it holding
            ok = True; val = None
            for it in p['items']:
                if it['kind'] in ('load', 'store'):
                    i = tok_val(it['idx'], env); L = tok_val(it['len'], env)
                    if i is None or L is None:
                        raise SystemExit(f'label {k}: an unknown index or length {it}')
                    if not (0 <= s64(i % M64) < s64(L)):
                        return total + it['at'], 'fault'
                    if it['kind'] == 'load' and it['base'] == 'w9':
                        val = src[s64(i % M64)]
                    continue
                neg, a, op, w, b = test_parts(it['text'])
                x = val if a == '?' else tok_val(a, env)
                y = tok_val(b, env)
                if x is None or y is None:
                    raise SystemExit(f'label {k}: an unknown test {it}')
                if op == 'aeq':
                    r = (x % M64) == (y % M64)
                else:
                    r = {'eq': x == y, 'ult': x < y, 'ule': x <= y}[op]
                r = (not r) if neg else r
                if it['neg']:
                    r = not r
                if not r:
                    ok = False; break
            if ok:
                taken = p; break
        if taken is None:
            raise SystemExit(f'label {k}: no path for {env}')
        if taken['kind'] == 'ret':
            return total + taken['price'], 'ret'
        total += taken['price']
        env = {j: tok_val(v, env) for j, v in taken['words'].items() if j != 0}
        env = {j: v for j, v in env.items() if v is not None}
        k = taken['to']
    raise SystemExit('no end')

# ---------------------------------------------------------------- 4. the checker's rules
RULES = dict(xtest_off=True, dload=True, any=False, mid=True)   # the pinned checker has no ANY arm (StepsCheck2 has; strlcpy needs none)

class Refuse(Exception):
    pass

def x_test(text, px, box, rules):
    """X-TEST: the interval of x where the test is TRUE, or None if the rules do not read it"""
    neg, a, op, w, b = test_parts(text)
    if w != 'w64' or op == 'aeq':
        return None
    first = a.startswith('w')
    m = TOK.fullmatch(a if first else b); num = b if first else a
    if not m or m.group(3) or int(m.group(1)) != px or not re.fullmatch(r'\d+', num):
        return None
    c, k = int(m.group(2) or 0), int(num)
    if op == 'eq':
        if c != 0 and not rules['xtest_off']:
            return None
        v = (k - c) % M64
        S = (v, v)
    elif c != 0:
        return None
    elif op == 'ule':
        S = (0, k) if first else (k, M64)
    elif op == 'ult':
        S = (0, k - 1) if first else (k + 1, M64)
    return S, neg

def refine(box, S, truth):
    """refine2: inside S if truth, else the one-sided complement (or nothing)"""
    lo, hi = box
    if truth:
        lo, hi = max(lo, S[0]), min(hi, S[1])
    elif S[0] <= lo:
        lo = max(lo, S[1] + 1)
    elif hi <= S[1]:
        hi = min(hi, S[0] - 1)
    return (lo, hi)

def idx_off(tok, pi):
    """D-IDX: the index word as pi + c (c an Int), through checked AOps only; None otherwise. A claim with no index word
    (pi None: d = toNat len, the index taken as 0) reads a constant index k as c = k."""
    if pi is None:
        return int(tok) if re.fullmatch(r'\d+', tok) else None
    m = TOK.fullmatch(tok)
    if not m or int(m.group(1)) != pi:
        return None
    c = int(m.group(2) or 0)
    if c != 0 and not m.group(3):
        return None   # a mop add on the index: unknown
    return c

def x_off(tok, px):
    """X-MOP: the word as x + c through mops only"""
    m = TOK.fullmatch(tok)
    if not m or int(m.group(1)) != px or m.group(3):
        return None
    return int(m.group(2) or 0)

def walk_req(k, p, design, a, rules, need):
    """yield the least a_k each check of this path asks for (CHECK), given the callees' a"""
    e = design[k]
    bx, bd = e['bx'], e['bd']
    for it in p['items']:
        low = e['rx'] * bx[0] + e['rd'] * bd[0]
        if rules['mid']:
            need(it['at'] - low)
        if it['kind'] == 'test':
            r = x_test(it['text'], e['px'], bx, rules)
            if r is not None:
                S, neg = r
                bx = refine(bx, S, (not neg) ^ it['neg'])
        elif it['kind'] == 'load' and rules['dload'] and it['len'] == f"w{e['pl']}":
            c = idx_off(it['idx'], e['pi'])
            if c is not None and c >= 0:
                bd = (max(bd[0], c + 1), bd[1])
        if bx[1] < bx[0] or bd[1] < bd[0]:
            return
    corners = [(X, D) for X in bx for D in bd]
    if p['kind'] == 'ret':
        for X, D in corners:
            need(p['price'] - e['rx'] * X - e['rd'] * D)
        return
    if p['kind'] != 'call':
        raise Refuse(f'label {k}: {p}')
    k2 = p['to']; e2 = design[k2]
    # the callee's x
    if rules['any'] and e2['rx'] == 0 and e2['bx'] == FULL:
        fx = lambda X: 0
    else:
        tok = p['words'].get(e2['px'])
        c = x_off(tok, e['px']) if tok else None
        if tok and re.fullmatch(r'\d+', tok):
            v = int(tok)
            if not (e2['bx'][0] <= v <= e2['bx'][1]):
                raise Refuse(f'label {k} -> {k2}: x = {v} outside {e2["bx"]}')
            fx = lambda X, v=v: v
        elif c is None or c > 0 or -c > bx[0] or not (e2['bx'][0] - c <= bx[0] and bx[1] <= e2['bx'][1] - c):
            raise Refuse(f'label {k} -> {k2}: x is {tok} on {bx}, callee box {e2["bx"]}')
        else:
            fx = lambda X, c=c: X + c
    # the callee's d
    if rules['any'] and e2['rd'] == 0 and e2['bd'] == FULL:
        fd = lambda D: 0
    else:
        ti, tl = p['words'].get(e2['pi']), p['words'].get(e2['pl'])
        c = idx_off(ti, e['pi']) if ti else None
        if tl != f"w{e['pl']}" or c is None or c < 0 or c > bd[0] or not (e2['bd'][0] + c <= bd[0] and bd[1] <= e2['bd'][1] + c):
            raise Refuse(f'label {k} -> {k2}: d from index {ti} and length {tl} on {bd}, callee box {e2["bd"]}')
        fd = lambda D, c=c: D - c
    for X, D in corners:
        need(p['price'] + a[k2] + e2['rx'] * fx(X) + e2['rd'] * fd(D) - e['rx'] * X - e['rd'] * D)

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
def design_for(labels, rx, rd):
    """x is word 3 (nleft) in loop A and word 1 (dsize) at label 0; d = len (word 10) - index (word 5), the src cap; boxes FULL
    except where a label's own entry test is needed (label 2: nleft >= 1, so nleft - 1 is a word less 1)."""
    D = {}
    for k in labels:
        D[k] = dict(px=3, pi=5, pl=10, rx=0, rd=rd, bx=FULL, bd=FULL)
    D[15] = dict(px=3, pi=5, pl=10, rx=0, rd=0, bx=FULL, bd=FULL)
    D[0] = dict(px=1, pi=None, pl=10, rx=rx, rd=rd, bx=FULL, bd=FULL)   # label 0 sets the index to 0 for its callees
    for k in (1, 2, 3, 5):
        D[k] = dict(px=3, pi=5, pl=10, rx=rx, rd=rd, bx=(1, M64), bd=FULL)
    return D

# ---------------------------------------------------------------- run
def main():
    log = sys.argv[1]
    mainp, labels = parse(log)
    # the dispatcher's labels: those printed before the default arm repeats (0 .. the last label any path calls)
    last = max(p['to'] for k in labels for p in labels[k] if p['kind'] == 'call')
    labels = {k: v for k, v in labels.items() if k <= last}
    print(f'main: price {mainp["price"]}, {mainp["n"]} words: ' + ' '.join(f'{j}:{v}' for j, v in sorted(mainp["words"].items())))
    print(f'labels 0..{last}; paths {sum(len(v) for v in labels.values())}; refused {sum(p["kind"] == "refused" for v in labels.values() for p in v)}')
    for k in labels:
        for p in labels[k]:
            if p['kind'] == 'call' and p['to'] <= k:
                print(f'back edge {k} -> {p["to"]}: price {p["price"]}, words 3={p["words"].get(3)} 5={p["words"].get(5)} 6={p["words"].get(6)}')
    loads = sorted({(it['base'], it['len'], it['idx']) for v in labels.values() for p in v for it in p['items'] if it['kind'] == 'load'})
    stores = sorted({(it['base'], it['len'], it['idx']) for v in labels.values() for p in v for it in p['items'] if it['kind'] == 'store'})
    print(f'loads (base, len, idx): {loads}; stores: {stores}')
    # 3. the loops' trips, worst paths
    worst = lambda k, to: max(p['price'] for p in labels[k] if p['kind'] == 'call' and p['to'] == to)
    tripA = worst(2, 3) + worst(3, 5) + worst(5, 2)
    tripB = worst(12, 13) + worst(13, 12)
    print(f'loop A trip (2 -> 3 -> 5 -> 2, worst paths): {worst(2, 3)} + {worst(3, 5)} + {worst(5, 2)} = {tripA}')
    print(f'loop B trip (12 -> 13 -> 12, worst paths): {worst(12, 13)} + {worst(13, 12)} = {tripB}')
    rd, rx = tripB, tripA - tripB
    print(f'rates: rd = loop B = {rd}; rx = loop A - loop B = {rx}')
    # 4. the claims
    D = design_for(labels, rx, rd)
    a = least_a(labels, D)
    print('claims (label: x word, rx, x box, rd, d box, least a):')
    for k in sorted(D):
        e = D[k]
        print(f'  {k}: x=w{e["px"]} rx={e["rx"]} {e["bx"]} rd={e["rd"]} {e["bd"]} a={a[k]}')
    A = mainp['price'] + a[0]
    print(f'word program: {mainp["price"]} + {a[0]} + {rx} dsize + {rd} Ls = {A} + {rx} dsize + {rd} Ls; machine (+3): {A + 3} + {rx} dsize + {rd} Ls')
    assert not failing(labels, D, a, RULES), 'the least table must pass its own check'
    print(f'positive control: the rules accept the table: {not failing(labels, D, a, RULES)}')
    # 2. exact prices against the bound, on a grid of inputs
    rows = []
    for ds in range(0, 12):
        for Ls in range(0, 24):
            for z in list(range(0, Ls)) + [None]:
                src = [65] * Ls
                if z is not None:
                    src[z] = 0
                env = {j: tok_val(v, {}) for j, v in mainp['words'].items() if j != 0}
                env = {j: v for j, v in env.items() if v is not None}
                env[1] = ds
                env[9], env[10] = 1000, Ls          # src cap: base, length
                env[7], env[8] = 5000, max(ds, 1)   # dst cap: room for dsize cells
                price, how = run_exact(labels, env, src)
                bound = a[0] + rx * ds + rd * Ls
                rows.append((ds, Ls, z, price, how, bound))
    over = [r for r in rows if r[3] > r[5]]
    print(f'exact runs from label 0: {len(rows)} (dsize 0..11, Ls 0..23, every first-zero index and none); over the bound: {len(over)}')
    slack = min(r[5] - r[3] for r in rows)
    tight = [r for r in rows if r[5] - r[3] == slack]
    print(f'least slack {slack} at (dsize, Ls, zero at, price, end) = {[(r[0], r[1], r[2], r[3], r[4]) for r in tight[:4]]}')
    print(f'ends: ret {sum(r[4] == "ret" for r in rows)}, fault {sum(r[4] == "fault" for r in rows)}')
    kinds = {}
    for r in tight:
        key = (r[4], 'no zero' if r[2] is None else 'a zero', 'dsize 0' if r[0] == 0 else 'dsize >= 1')
        kinds[key] = kinds.get(key, 0) + 1
    print(f'the {len(tight)} runs at slack {slack}, by (end, zero, dsize): {sorted(kinds.items())}')
    amid = least_a(labels, D, dict(RULES, mid=False))
    print(f'without the checks at tests and loads (adler_claims.py\'s model) the least a would differ at labels '
          f'{ {k: (amid[k], a[k]) for k in D if amid[k] != a[k]} } (as (without, with))')
    o1 = sum(r[3] > a[0] + rx * r[0] + (rd - 1) * r[1] for r in rows)
    o2 = sum(r[3] > a[0] + (rx - 1) * r[0] + rd * r[1] for r in rows)
    o3 = sum(r[3] > a[0] - 1 + rx * r[0] + rd * r[1] for r in rows)
    print(f'the same runs can fail: over a bound with {rd - 1} per cell: {o1}; with {rx - 1} per dsize: {o2}; with a = {a[0] - 1}: {o3}')
    big = [r for r in rows if r[0] == 7 and r[2] is not None and r[1] == 23]
    print('dsize 7, Ls 23, exact / bound by the zero index: ' + ', '.join(f'{r[2]}: {r[3] / r[5]:.3f}' for r in big[::5]))
    # 5. the controls
    def mod(D0, ks, key, val):
        D1 = {k: dict(v) for k, v in D0.items()}
        for k in ks:
            D1[k][key] = val
        return D1
    withd = [k for k in D if D[k]['rd'] == rd]
    withx = [k for k in D if D[k]['rx'] == rx and rx > 0]
    print(f'LX0 rd {rd} -> 0 at every label (the claims in a word alone; no word counts loop B down): fails at '
          f'{failing(labels, mod(D, list(D), "rd", 0), a, RULES)}')
    print(f'LX1 rd {rd} -> {rd - 1} at labels {withd}: fails at {failing(labels, mod(D, withd, "rd", rd - 1), a, RULES)}')
    print(f'LX2 rx {rx} -> {rx - 1} at labels {withx}: fails at {failing(labels, mod(D, withx, "rx", rx - 1), a, RULES)}')
    print(f'LX3 the rules without D-LOAD: fails at {failing(labels, D, a, dict(RULES, dload=False))}')
    print(f'LX4 the rules without the offset in X-TEST: fails at {failing(labels, D, a, dict(RULES, xtest_off=False))}')
    print(f'LX5 the length word is dst\'s (word 8, not 10) at every label: fails at {failing(labels, mod(D, list(D), "pl", 8), a, RULES)}')
    aany = least_a(labels, D, dict(RULES, any=True))
    print(f'NOT A CONTROL: with StepsCheck2\'s ANY arm added the least table is the same: {aany == a} (the pinned checker has none)')
    print('claims table for Lean (label: px, pi, pl, a, rx, rd, x lo, x hi, d lo, d hi):')
    for k in sorted(D):
        e = D[k]
        print(f'  {k}: {e["px"]}, {e["pi"]}, {e["pl"]}, {a[k]}, {e["rx"]}, {e["rd"]}, {e["bx"][0]}, {e["bx"][1]}, {e["bd"][0]}, {e["bd"][1]}')
    return labels, D, a, rows

def addendum1(labels, D, a, rows):
    """ADDENDUM 1 (after the non-author read of 788bddf3, F3 and F5; written before LX6 is run in Lean)."""
    back = max(((k, p['to']) for k in labels for p in labels[k] if p['kind'] == 'call' and p['to'] <= k))
    loop = sorted({back[1], back[0]})
    a6 = {k: (v - 1 if k in loop else v) for k, v in a.items()}
    print(f'LX6 the a of loop B\'s labels {loop} (the back edge {back[0]} -> {back[1]}) one less each '
          f'({", ".join(f"{k}: {a[k]} -> {a6[k]}" for k in loop)}): fails at {failing(labels, D, a6, RULES)}; '
          f'without CHECK at tests and loads: fails at {failing(labels, D, a6, dict(RULES, mid=False))}')
    prem = [r for r in rows if r[2] is not None]   # a zero within src: L < Ls, as strlcpy_x86_reaches's premises ask
    print(f'NL4 on the runs that meet the theorem\'s premises (a zero in src): {len(prem)} runs, ends '
          f'{sorted({r[4] for r in prem})}; over the bound {sum(r[3] > r[5] for r in prem)}; least slack {min(r[5] - r[3] for r in prem)}; '
          f'largest exact / bound {max(r[3] / r[5] for r in prem):.4f}')
    off = [r for r in rows if r[2] is None]
    print(f'NL4 on the runs with no zero in src (outside the premises): {len(off)} runs, ends {sorted({r[4] for r in off})}; '
          f'meeting the bound exactly {sum(r[3] == r[5] for r in off)}')

if __name__ == '__main__':
    if '--addendum1' in sys.argv:
        import io, contextlib
        sys.argv.remove('--addendum1')
        with contextlib.redirect_stdout(io.StringIO()):
            got = main()
        addendum1(*got)
    else:
        main()
