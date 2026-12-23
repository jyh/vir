#!/usr/bin/env python3
"""STATUS-vir row 1025 (PRICE-STEPS-ADLER-J): adler_claims.py (row 996) with six named changes made by a script
(mk_adlerj_claims.py, in the seat's kit of row 1025): Y1 it reads one report of probes/steps2/AdlerJPaths.lean's log, `TERM plain` or
`TERM hardened`, by adlerj_census.py's reader; Y2 a FAULT path is a leaf (its price only); Y3 a test the printer does not follow
(`?`, a let-block's byte test) is unknown; Y4 the design's rates are read from the log's cycles, not written in; Y5 a rule
`letblock` (StepsCheck2K's let-blocks), Y6 its control AX6 (StepsCheck2 itself) and the command line. Row 996's text follows.
From the log of probes/steps2/AdlerPaths.lean (its #eval prints adler32_z's compiled dispatcher, path by path), derive
  1. each label's paths: tests, price, end;
  2. the EXACT price of the word program from label 0 for every len in [0, N], and for sampled longer ones (a test on an unknown
     word: both arms, the larger);
  3. the loops: each back edge's price and the words it changes;
  4. the least `a` of every label's claim for a GIVEN design (which words, rates, boxes: `design_for`, an input), by the corner rule
     of StepsCheck's callOk and line_le, extended to two words (four corners), to a 32-bit add of a constant, and to a claim with no
     rate taking any word (the rules TWIN);
  5. the controls AX1 to AX5: which labels fail when the table or the rules change, with the a of 4 kept.
Nothing here is typed from the code: prices, tests and words come from the log.
usage (from brownfield/): python3 -B probes/steps2/adlerj_claims.py logs/bf-1299.log plain|hardened [N]
"""
import re, sys

sys.setrecursionlimit(1_000_000)
M64, M32 = 2 ** 64, 2 ** 32

# ---------------------------------------------------------------- parse
def parse_first(path):
    lines = open(path, encoding='utf-8').read().splitlines()
    main, labels, cur = None, {}, None
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('table length'):
            m = re.search(r'MAIN: price (\d+) f=(\S+) words\((\d+)\) (.*)$', ln)
            main = (int(m.group(1)), m.group(2), int(m.group(3)), m.group(4))
        elif ln.startswith('LABEL '):
            cur = int(ln.split()[1]); labels[cur] = []
        elif ln.startswith('  RET price'):
            m = re.match(r'  RET price (\d+) \| ?(.*)$', ln)
            labels[cur].append(dict(kind='ret', price=int(m.group(1)), tests=split_tests(m.group(2)), words={}))
        elif ln.startswith('  CALL'):
            m = re.match(r'  CALL f=(\S+) to (\S+) price (\d+) \| ?(.*)$', ln)
            w = re.match(r'\s+words\((\d+)\) ?(.*)$', lines[i + 1]); i += 1
            words = {}
            for item in w.group(2).split():
                j, v = item.split(':', 1); words[int(j)] = v
            labels[cur].append(dict(kind='call', f=m.group(1), to=int(m.group(2)), price=int(m.group(3)),
                                    tests=split_tests(m.group(4)), words=words, n=int(w.group(1))))
        elif ln.strip().startswith(('REFUSED', 'DEAD')):
            labels[cur].append(dict(kind='refused', text=ln.strip()))
        i += 1
    return main, labels

def split_tests(s):
    s = s.strip()
    return [t.strip() for t in s.split(' ; ')] if s else []

# Y1: the reader of AdlerJPaths.lean's two reports
TERM = None   # set by main from the command line: plain or hardened

def _census():
    import importlib.util, os
    here = os.path.dirname(os.path.abspath(__file__))
    spec = importlib.util.spec_from_file_location('adlerj_census', os.path.join(here, 'adlerj_census.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def parse(path):
    c = _census()
    return c.parse_new(c.split_reports(open(path, encoding='utf-8').read())[TERM])

# ---------------------------------------------------------------- concrete evaluation
def compile_test(t):
    """a test string -> a function env -> True/False/None, parsed once"""
    if t in ('?', 'NOT ?'):   # Y3: a test value the printer does not follow
        return lambda env: None
    neg = False
    if t.startswith('NOT '):
        neg = True; t = t[4:]
    assert t.startswith('[') and t.endswith(']'), t
    t = t[1:-1]
    if t.startswith('!(') and t.endswith(')'):
        neg = not neg; t = t[2:-1]
    a, op, b = t.split(' ')
    opn = op.replace('VIRL2.Cmp.', '').replace('.VIRL2.Width.', '.')
    base, _, width = opn.partition('.')
    fa, fb = compile_operand(a), compile_operand(b)
    rel = {'eq': lambda x, y: x == y, 'ult': lambda x, y: x < y, 'ule': lambda x, y: x <= y}[base]
    w32 = width == 'w32'
    def f(env):
        va, vb = fa(env), fb(env)
        if va is None or vb is None:
            return None
        if w32:
            va, vb = va % M32, vb % M32
        r = rel(va, vb)
        return (not r) if neg else r
    return f

def compile_operand(tok):
    if tok == '?' or tok.startswith('['):
        return lambda env: None
    m = re.fullmatch(r'w(\d+)([+-]\d+)?(~32)?(\*)?', tok)
    if m:
        j, c, mod = int(m.group(1)), int(m.group(2) or 0), (M32 if m.group(3) else M64)
        def g(env):
            v = env.get(j)
            return None if v is None else (v + c) % mod
        return g
    if re.fullmatch(r'-?\d+', tok):
        v = int(tok) % M64
        return lambda env: v
    raise ValueError(tok)

def exact(labels, tracked):
    """price from label k with the tracked words' values; unknown tests take the larger arm"""
    comp = {}
    for k, ps in labels.items():
        comp[k] = []
        for p in ps:
            if p['kind'] == 'refused':
                raise SystemExit(f'label {k}: {p}')
            tests = [compile_test(t) for t in p['tests']]
            words = {j: compile_operand(p['words'][j]) if j in p['words'] else (lambda env: None) for j in tracked}
            comp[k].append((p['kind'], p['price'], p.get('to'), tests, words))
    memo = {}
    def go(k, key):
        r = memo.get((k, key))
        if r is not None:
            return r
        env = dict(zip(tracked, key))
        best = None
        for kind, price, to, tests, words in comp[k]:
            if any(f(env) is False for f in tests):
                continue
            if kind in ('ret', 'fault'):   # Y2
                c = price
            else:
                c = price + go(to, tuple(words[j](env) for j in tracked))
            best = c if best is None else max(best, c)
        if best is None:
            raise SystemExit(f'label {k}: no path for {env}')
        memo[(k, key)] = best
        return best
    return go

# ---------------------------------------------------------------- the claims' corner rule
# RULES: w32 = follow a 32-bit add/sub of a constant on a tracked word, and a 32-bit test of it, when the box keeps it in
# one window of 2^32 (the twin's new abstract forms); anyword = a callee claim with rate 0 over the whole range takes any word.
TWIN = dict(w32=True, anyword=True, letblock=True)   # Y5

class Refuse(Exception):
    pass

def w32_offset(lo, hi, c):
    if lo + c >= 0 and hi + c < M32:
        return c
    if lo + c >= M32 and hi + c < 2 * M32:
        return c - M32
    return None

def refine_box(tests, box, rules):
    """tests on the tracked words only; box = {word: (lo, hi)}. Returns the box or None if empty, and the unread tests."""
    box = dict(box); unread = []
    for t in tests:
        if t in ('?', 'NOT ?'):   # Y3
            unread.append(t); continue
        neg = t.startswith('NOT ')
        s = t[4:] if neg else t
        s = s[1:-1]
        if s.startswith('!(') and s.endswith(')'):
            neg = not neg; s = s[2:-1]
        a, op, b = s.split(' ')
        opn = op.replace('VIRL2.Cmp.', '').replace('.VIRL2.Width.', '.')
        base, _, width = opn.partition('.')
        mw = re.fullmatch(r'w(\d+)([+-]\d+)?(~32)?', a if a.startswith('w') else b)
        num = b if a.startswith('w') else a
        if not mw or not re.fullmatch(r'\d+', num) or int(mw.group(1)) not in box:
            unread.append(t); continue
        w, c, k = int(mw.group(1)), int(mw.group(2) or 0), int(num)
        lo, hi = box[w]
        if mw.group(3):
            c = w32_offset(lo, hi, c) if rules['w32'] else None
            if c is None:
                unread.append(t); continue
        elif c != 0:
            unread.append(t); continue
        if base == 'eq':
            S = (k - c, k - c)
        elif base == 'ult':
            S = (0, k - c - 1) if a.startswith('w') else (k - c + 1, M64)
        elif base == 'ule':
            S = (0, k - c) if a.startswith('w') else (k - c, M64)
        if not neg:
            lo, hi = max(lo, S[0]), min(hi, S[1])
        else:   # the complement of an interval: a one-sided part only, as StepsCheck's refine
            if S[0] <= lo:
                lo = max(lo, S[1] + 1)
            elif hi <= S[1]:
                hi = min(hi, S[0] - 1)
        if hi < lo:
            return None, unread
        box[w] = (lo, hi)
    return box, unread

def lin_of(v, box, rules):
    """a callee word as (word, offset) of a tracked word, ('con', value), or None"""
    if v is None:
        return None
    m = re.fullmatch(r'w(\d+)([+-]\d+)?(~32)?(\*)?', v)
    if m and int(m.group(1)) in box and not m.group(4):
        w, c = int(m.group(1)), int(m.group(2) or 0)
        if m.group(3):
            if not rules['w32']:
                return None
            c = w32_offset(box[w][0], box[w][1], c)
            return None if c is None else (w, c)
        return (w, c)
    if re.fullmatch(r'\d+', v):
        return ('con', int(v))
    return None

def path_req(k, p, design, a, rules):
    """the least a_k this path asks for, None if its box is empty; Refuse if the checker cannot take it"""
    if not rules.get('letblock', True) and (p.get('lets') or p['kind'] == 'fault'):   # Y5
        raise Refuse(f'label {k}: a let-block')
    rates, box0 = design[k]
    box, unread = refine_box(p['tests'], box0, rules)
    if box is None:
        return None
    corners = [{}]
    for w, (lo, hi) in box.items():
        corners = [{**c, w: v} for c in corners for v in (lo, hi)]
    if p['kind'] in ('ret', 'fault'):   # Y2
        return max(p['price'] - sum(rates[w] * c[w] for w in rates) for c in corners)
    if p['kind'] != 'call':
        raise Refuse(f'label {k}: {p}')
    k2 = p['to']
    if k2 not in design:
        raise Refuse(f'label {k} -> {k2}: no claim')
    rates2, box2 = design[k2]
    req = None
    for c in corners:
        val = p['price'] + a[k2]
        for w2, r2 in rates2.items():
            if rules['anyword'] and r2 == 0 and box2[w2] == (0, M64):
                continue
            lv = lin_of(p['words'].get(w2), box, rules)
            if lv is None:
                raise Refuse(f'label {k} -> {k2}: word {w2} is {p["words"].get(w2)} (rate {r2})')
            x2 = lv[1] if lv[0] == 'con' else c[lv[0]] + lv[1]
            if not (box2[w2][0] <= x2 <= box2[w2][1]):
                raise Refuse(f'label {k} -> {k2}: word {w2} = {x2} outside {box2[w2]} at corner {c}')
            val += r2 * x2
        val -= sum(rates[w] * c[w] for w in rates)
        req = val if req is None else max(req, val)
    return req

def least_a(labels, design, rules=TWIN, iters=200):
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
    raise SystemExit('no fixpoint: some loop is not paid for by its rate')

def failing(labels, design, a, rules):
    """the labels whose claim, with these a, the checker does not accept, and why (the first reason)"""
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

# ---------------------------------------------------------------- run
def main():
    log = sys.argv[1]
    global TERM
    TERM = sys.argv[2]
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 5552 + 64
    (mprice, mf, mn, mwords), labels = parse(log)
    nl = len([k for k in labels if any(p['kind'] == 'call' for p in labels[k])])
    print(f'main: price {mprice}, calls label {mwords.split()[0]}, {mn} words: {mwords}')
    print(f'labels printed: {len(labels)}; with a call: {nl}; refused paths: {sum(p["kind"] == "refused" for k in labels for p in labels[k])}')
    # exact prices, tracking words 2, 5, 7 (the words the tests read)
    tracked = (2, 5, 7)
    go = exact(labels, tracked)
    cost = {L: go(0, (L, None, None)) for L in range(N + 1)}
    sample = sorted(set(range(16, 80)) | set(range(5480, 5640)) | set(range(11000, 11200, 7)) | {16000, 16001, 22000})
    for L in sample:
        for L2 in (L, L + 5552):
            if L2 not in cost:
                cost[L2] = go(0, (L2, None, None))
    print(f'exact word price from label 0: len 0 {cost[0]}, 1 {cost[1]}, 15 {cost[15]}, 16 {cost[16]}, 5551 {cost[5551]}, 5552 {cost[5552]}, {N} {cost[N]}; {len(cost)} lengths computed')
    inc = {cost[L + 5552] - cost[L] for L in sample}
    print(f'cost(len + 5552) - cost(len) on {len(sample)} sampled len >= 16 (up to {max(sample)}): {sorted(inc)}')
    chunk = max(inc)
    B = -(-chunk // 5552)
    print(f'rate for 5552 bytes: {chunk} / 5552 = {chunk / 5552:.4f} -> b = {B}')
    A = max(c - B * L for L, c in cost.items())
    Larg = max(cost, key=lambda L: cost[L] - B * L)
    print(f'least A with cost(len) <= A + {B} len on the {len(cost)} lengths computed: A = {A}, at len {Larg}')
    # the cycles, read off the paths
    for k in labels:
        for p in labels[k]:
            if p['kind'] == 'call' and p['to'] <= k:
                print(f'back edge {k} -> {p["to"]}: price {p["price"]}, tests {p["tests"]}, words 5={p["words"].get(5)} 7={p["words"].get(7)}')
    # the claims for the design
    D = design_for(labels, B)
    a = least_a(labels, D)
    print('claims (label: rates, box, least a):')
    for k in sorted(D):
        print(f'  {k}: {D[k][0]} {D[k][1]} a={a[k]}')
    print(f'word program: {mprice} + {a[0]} + {B} len = {mprice + a[0]} + {B} len; machine (+3): {mprice + a[0] + 3} + {B} len')
    worst = max(cost[L] - (a[0] + B * L) for L in cost)
    print(f'check: max over the {len(cost)} lengths of exact - claim(0) = {worst} (must be <= 0)')
    big = [(L, (mprice + cost[L]) / (mprice + a[0] + B * L)) for L in (1000, 5552, N, 16000 + 5552, 22000 + 5552)]
    print('exact / bound (word program): ' + ', '.join(f'len {L}: {r:.4f}' for L, r in big))
    assert not failing(labels, D, a, TWIN), 'the least table must pass its own check'
    print(f'positive control: the twin rules accept the table: {not failing(labels, D, a, TWIN)}')
    # THE CONTROLS, each a change to the table or to the rules with the a above kept
    def with_rates(D0, ks, w, r):
        D1 = {k: (dict(v[0]), dict(v[1])) for k, v in D0.items()}
        for k in ks:
            D1[k][0][w] = r
        return D1
    inner = [k for k in D if 7 in D[k][0]]
    print(f'AX1 inner rate {D[inner[0]][0][7]} -> {D[inner[0]][0][7] - 1} at labels {inner}: fails at {failing(labels, with_rates(D, inner, 7, D[inner[0]][0][7] - 1), a, TWIN)}')
    outer = [k for k in D if D[k][0].get(5) == B or D[k][0].get(2) == B]
    D2 = {k: (dict(v[0]), dict(v[1])) for k, v in D.items()}
    for k in outer:
        for w in D2[k][0]:
            if D2[k][0][w] == B:
                D2[k][0][w] = B - 1
    print(f'AX2 rate {B} -> {B - 1} at labels {outer}: fails at {failing(labels, D2, a, TWIN)}')
    D3 = {k: (dict(v[0]), dict(v[1])) for k, v in D.items()}
    a3 = dict(a)
    for k in inner:
        hi7 = D3[k][1][7][1]
        a3[k] = a[k] + D3[k][0][7] * hi7
        del D3[k][0][7]; del D3[k][1][7]
    one = dict(w32=False, anyword=False)
    print(f'AX3 the one-word checker on the table projected to one word (labels {inner}: a + rate * {hi7}): fails at {failing(labels, D3, a3, one)}')
    print(f'AX4 the twin without "a claim with no rate takes any word": fails at {failing(labels, D, a, dict(w32=True, anyword=False))}')
    print(f'AX5 the twin without the 32-bit forms: fails at {failing(labels, D, a, dict(w32=False, anyword=True))}')
    print(f'AX6 StepsCheck2 itself (no let-block, no FAULT leaf): fails at {failing(labels, D, a, dict(w32=True, anyword=True, letblock=False))}')
    print('claims table for Lean (label: pos x, pos y, a, rate x, rate y, x lo, x hi, y lo, y hi):')
    for k in range(max(p['to'] for kk in labels for p in labels[kk] if p['kind'] == 'call') + 1):
        rates, box = D[k]
        ws = list(rates)
        x = ws[0]; y = ws[1] if len(ws) > 1 else None
        print(f'  {k}: {x}, {y if y is not None else "-"}, {a[k]}, {rates[x]}, {rates[y] if y else 0}, {box[x][0]}, {box[x][1]}, {box[y][0] if y else "-"}, {box[y][1] if y else "-"}')

def design_for(labels, B):
    """THE DESIGN (an input, not derived): which word each label's claim reads, its rate, its box. Word 2 is len at label 0,
    word 5 the copy that counts down, word 7 the counter n of the inner loop. Y4: the loop rates are read from the log's cycles."""
    full = (0, M64)
    def ep(a, b):
        return max(p['price'] for p in labels[a] if p['kind'] == 'call' and p['to'] == b)
    inner = ep(18, 19) + ep(19, 18)
    r16 = -(-(ep(23, 24) + ep(24, 23)) // 16)
    rs = ep(10, 11) + ep(11, 10)
    rt = ep(26, 27) + ep(27, 26)
    D = {}
    for k in labels:
        D[k] = ({5: 0}, {5: full})
    D[0] = ({2: B}, {2: full})
    for k in (6, 8, 15, 16, 20):
        D[k] = ({5: B}, {5: full})
    D[17] = ({5: B}, {5: (5552, M64)})
    for k in (18, 19):
        D[k] = ({5: B, 7: inner}, {5: full, 7: (1, 347)})
    for k in (21, 22, 23):
        D[k] = ({5: r16}, {5: (0, 5551)})
    D[24] = ({5: r16}, {5: (16, 5551)})
    for k in (9, 10):
        D[k] = ({5: rs}, {5: (0, 15)})
    D[11] = ({5: rs}, {5: (0, 14)})
    for k in (25, 26):
        D[k] = ({5: rt}, {5: (0, 15)})
    D[27] = ({5: rt}, {5: (0, 14)})
    return D

if __name__ == '__main__':
    main()
