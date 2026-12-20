#!/usr/bin/env python3
"""STATUS-vir row 1010 (PRICE-STEPS-DN, arm C's instance, BEFORE any Lean of it): from the log of probes/steps2/DnPaths.lean (fourth
version: op names, let-blocks, FAULT leaves), derive a claim for every label of dn_expand's dispatcher by modelling
Brownfield/StepsCheckG.lean's `chkG` as the Lean code does, re-check every claim against every printed path, and read the start from
MAIN's lead as `startG` does. Nothing is typed from the code: words, prices, tests, loads, stores, calls and the step k come from the
log; the rates are derived from the loops' prices.
Second version (after ADDENDUM 3; the checker at c88cec73, green at bf-1252): the first measure is h = toNat (cdiv (L.toInt - I32 I) k),
cdiv x k = (x + k - 1) / k, k = ParG.k (derived here: the outer loop's step on I, 2); startG reads a constant bound (boundG). The first
version (at 7bce6ed9, the checker at 029627f2) found the two refusals the fix answers; its output is in git there.

The model, each rule named by the Lean definition it copies (StepsCheckG.lean line at c88cec73; Box in StepsCheck2.lean):
  AVG values          `AVG` (103): top, con w, rng n a b, idx c, len, gi c, gs c, gl.
  entry words         `entryG` (340): word 0 = con k; pI = gi 0 (con 0 if zi); pL = gl; pi = idx 0 (con 0 if zi); pl = len; else top.
  AOps                `arithG` (131): eq con con; add idx con / con idx; sub idx con; add/sub gl (con 0) = gl; all else top.
  mops                `mopG k` (153): chk.addNsw.w32 [gi c, con d] = gi (c + I32 d); sext.p32_64 [gi c] = gs c; ofInt.w64 [gl] = gl,
                      [con c] = con c; cmp.slt.w64 [gs c, gl] = rng false (c / k + 1) 2^64 if 0 <= c, 0 < k, k | c; all else top.
  bnot                `notG` (125).  a loaded cell: top (chkG's load pushes `.top`, 316-318).
  tests               `refineG` (163) on the test's value; the check before it at the box BEFORE the test (chkG 328-331).
  loads, stores       `ldRef` (180) with `ioff` (174): D-LOAD and D-STORE, the same rule (chkG 316-322, chkLet 286-294).
  let-blocks          chkG's letE (310-315): a first part that is not a `ret` is checked by `chkLet` (277) at s + 7; inside it a
                      `ret` checks and hands on (280), a nested non-ret letE is REFUSED (285), an app is refused (295), a load at a
                      negative constant (`negIdx`, 267) is a FAULT leaf, accepted after its own price check (288).
  calls               `callOkG` (252): the label word a constant k with an entry; the word count n; `ziOk` (233); `gOk k` (223) with
                      `goff` (186): 0 <= c, 0 < k, k | c, c/k <= the caller's low end of h, l + c/k <= it, its high end <= h' + c/k;
                      `dOk` (238) with `ioff`; `fitsG` (247) at the four corners with `gcut k` (230) = c / k and `dcut` (244).
  CHECK               at every node `B.empty || price <= low a rx rd B` (Box.empty, low: StepsCheck2 93, 101). The printer prints the
                      price at every test, load, store, let bracket and path end; a node it does not print (a mop, a letE whose first
                      part is a ret) sits between two printed ones with no box change, so its check is implied by the next printed one.
  the start           `startG` (1265) over `leadG` (1235), `mainG` (1246) and `boundG` (1251): `gl` or a constant at the bound place.
How the printer's names map to AVG (the risky part; each assumption is printed again in the output):
  `wI` is the entry word I unchanged; `wI+c*` is ONE checked AOp add/sub of c (the printer folds a chain and keeps `*` if any step was an
  AOp); `wI+c` with c != 0 and no `*` came through 64-bit mop adds, which mopG reads as top; `wI+c~32` is a 32-bit add/sub, top.
usage (from brownfield/): python3 -I -B probes/steps2/dn_claims.py logs/bf-1238.log [probes/steps2/dn_claims.out]
Exit 0 iff every label passes and the start is accepted.
"""
import math, re, sys

M64 = 2 ** 64
TOP = ('top',)
LEN = ('len',)
GL = ('gl',)

OUT = []

def say(s=''):
    OUT.append(s)
    print(s)

def s64(w):
    w %= M64
    return w - M64 if w >= 2 ** 63 else w

def i32(w):
    v = w % 2 ** 32
    return v - 2 ** 32 if v >= 2 ** 31 else v

def sub(x, c):
    """Nat subtraction, as Lean's on Nat"""
    return x - c if x >= c else 0

# ---------------------------------------------------------------- the printer's values, parsed
class Src:
    def __init__(self, s):
        self.s, self.i = s, 0

    def peek(self, t):
        return self.s.startswith(t, self.i)

    def eat(self, t):
        if not self.s.startswith(t, self.i):
            raise ValueError(f'expected {t!r} at {self.i}: {self.s[self.i:self.i + 60]!r}')
        self.i += len(t)

    def rx(self, pat):
        m = re.compile(pat).match(self.s, self.i)
        if m:
            self.i = m.end()
        return m

    def token(self):
        j = self.s.find(' ', self.i)
        j = len(self.s) if j < 0 else j
        t = self.s[self.i:j]
        self.i = j
        return t

def value(p):
    if p.peek('<'):
        p.eat('<')
        m = p.rx(r'VIRL2\.MOp\.(\w+)')
        if m:
            params = []
            while p.peek(' ('):
                p.eat(' (')
                j = p.s.index(')', p.i)
                params.append(p.s[p.i:j])
                p.i = j + 1
            p.eat(' ')
            args = []
            if not p.peek('>'):
                args.append(value(p))
                while p.peek(', '):
                    p.eat(', ')
                    args.append(value(p))
            p.eat('>')
            return ('mop', m.group(1), tuple(params), tuple(args))
        m = p.rx(r'M(\d+)\[')
        if m:
            ix = value(p)
            p.eat(']')
            p.eat('>')
            return ('cell', int(m.group(1)), ix)
        u = value(p)
        p.eat(' ')
        op = p.token()
        p.eat(' ')
        v = value(p)
        p.eat('>')
        return ('aop', op, u, v)
    if p.peek('['):
        p.eat('[')
        t = tst(p)
        p.eat(']')
        return t
    m = p.rx(r'w(\d+)([+-]\d+)~32')
    if m:
        return ('nar', int(m.group(1)), int(m.group(2)))
    m = p.rx(r'w(\d+)([+-]\d+)?(\*)?')
    if m:
        return ('lin', int(m.group(1)), int(m.group(2) or 0), bool(m.group(3)))
    m = p.rx(r'-?\d+')
    if m:
        return ('num', int(m.group(0)))
    if p.peek('?'):
        p.eat('?')
        return TOP
    raise ValueError(f'no value at {p.i}: {p.s[p.i:p.i + 60]!r}')

def tst(p):
    if p.peek('!('):
        p.eat('!(')
        t = tst(p)
        p.eat(')')
        return ('not', t)
    u = value(p)
    p.eat(' ')
    op = p.token()
    p.eat(' ')
    v = value(p)
    m = re.fullmatch(r'VIRL2\.Cmp\.(\w+)\.VIRL2\.Width\.(\w+)', op)
    if m:
        return ('cmp', m.group(1), m.group(2), u, v)
    return ('aopt', op, u, v)

def show(t):
    """print a parsed value back in the printer's form (the parser's positive control)"""
    k = t[0]
    if k == 'top':
        return '?'
    if k == 'num':
        return str(t[1])
    if k == 'lin':
        i, c, st = t[1:]
        return (f'w{i}' if c == 0 else f'w{i}{c}' if c < 0 else f'w{i}+{c}') + ('*' if st else '')
    if k == 'nar':
        return f'w{t[1]}{"" if t[2] < 0 else "+"}{t[2]}~32'
    if k == 'mop':
        return '<VIRL2.MOp.' + t[1] + ''.join(f' ({q})' for q in t[2]) + ' ' + ', '.join(show(a) for a in t[3]) + '>'
    if k == 'cell':
        return f'<M{t[1]}[{show(t[2])}]>'
    if k == 'aop':
        return f'<{show(t[2])} {t[1]} {show(t[3])}>'
    return '[' + show_tst(t) + ']'

def show_tst(t):
    if t[0] == 'not':
        return f'!({show_tst(t[1])})'
    if t[0] == 'cmp':
        return f'{show(t[3])} VIRL2.Cmp.{t[1]}.VIRL2.Width.{t[2]} {show(t[4])}'
    return f'{show(t[2])} {t[1]} {show(t[3])}'

def parse_words(s):
    p, ws = Src(s), {}
    while p.i < len(p.s):
        m = p.rx(r'(\d+):')
        if not m:
            raise ValueError(f'words: {s[p.i:p.i + 60]!r}')
        ws[int(m.group(1))] = value(p)
        if p.i < len(p.s):
            p.eat(' ')
    return ws

def parse_items(s):
    p, out = Src(s), []
    while p.i < len(p.s):
        if p.peek('LET{@'):
            p.eat('LET{@')
            out.append(dict(kind='let', at=int(p.rx(r'\d+').group(0))))
        elif p.peek('}@'):
            p.eat('}@')
            out.append(dict(kind='endlet', at=int(p.rx(r'\d+').group(0))))
        elif p.peek('{LOAD c') or p.peek('{STORE c'):
            kind = 'load' if p.peek('{LOAD') else 'store'
            p.eat('{LOAD c' if kind == 'load' else '{STORE c')
            off = int(p.rx(r'\d+').group(0))
            p.eat(' idx=')
            ix = value(p)
            p.eat(' base=')
            base = value(p)
            p.eat(' len=')
            ln = value(p)
            p.eat('}@')
            out.append(dict(kind=kind, off=off, idx=ix, base=base, len=ln, at=int(p.rx(r'\d+').group(0))))
        else:
            neg = False
            if p.peek('NOT '):
                p.eat('NOT ')
                neg = True
            v = value(p)
            p.eat('@')
            out.append(dict(kind='test', truth=not neg, val=v, at=int(p.rx(r'\d+').group(0))))
        if p.i < len(p.s):
            p.eat(' ; ')
    return out

def show_item(it):
    k = it['kind']
    if k == 'let':
        return f'LET{{@{it["at"]}'
    if k == 'endlet':
        return f'}}@{it["at"]}'
    if k in ('load', 'store'):
        return (f'{{{k.upper()} c{it["off"]} idx={show(it["idx"])} base={show(it["base"])} len={show(it["len"])}}}@{it["at"]}')
    return ('' if it['truth'] else 'NOT ') + show(it['val']) + f'@{it["at"]}'

def parse_log(path):
    lines = open(path, encoding='utf-8').read().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith('table length'))
    m = re.search(r'MAIN: price (\d+) f=(\S+) words\((\d+)\) ?(.*)$', lines[start])
    main = dict(price=int(m.group(1)), f=value(Src(m.group(2))), n=int(m.group(3)), words=parse_words(m.group(4)),
                text=m.group(4))
    labels, cur, i, roundtrip = {}, None, start + 1, [0, 0]
    while i < len(lines) and lines[i].strip():
        ln = lines[i]
        if ln.startswith('LABEL '):
            cur = int(ln.split()[1])
            labels[cur] = []
        else:
            m = re.match(r'  (RET|FAULT) price (\d+) \| ?(.*)$', ln)
            c = re.match(r'  (NON-TAIL \(depth \d+\) )?CALL f=(\S+) to (\S+) price (\d+) \| ?(.*)$', ln)
            if m:
                items = parse_items(m.group(3))
                labels[cur].append(dict(kind=m.group(1).lower(), price=int(m.group(2)), items=items))
                text = m.group(3)
            elif c:
                w = re.match(r'\s+words\((\d+)\) ?(.*)$', lines[i + 1])
                i += 1
                items = parse_items(c.group(5))
                labels[cur].append(dict(kind='call', nontail=bool(c.group(1)), f=value(Src(c.group(2))),
                                        to=value(Src(c.group(3))), price=int(c.group(4)), items=items,
                                        words=parse_words(w.group(2)), n=int(w.group(1)), wtext=w.group(2)))
                text = c.group(5)
                rt = ' '.join(f'{j}:{show(v)}' for j, v in sorted(labels[cur][-1]['words'].items()))
                roundtrip[1] += 1
                roundtrip[0] += rt == w.group(2).strip()
            elif ln.strip().startswith(('REFUSED', 'DEAD')):
                labels[cur].append(dict(kind='refused', text=ln.strip(), items=[]))
                text = None
            else:
                raise SystemExit(f'unparsed line {i + 1}: {ln[:100]}')
            if text is not None:
                roundtrip[1] += 1
                roundtrip[0] += ' ; '.join(show_item(it) for it in labels[cur][-1]['items']) == text.strip()
        i += 1
    return main, labels, roundtrip

# ---------------------------------------------------------------- AVG (StepsCheckG.lean 64-131)
def con(w):
    return ('con', w % M64)

def arithG(op, u, v):
    """arithG (92); the printer's op names: + - * <s <=s == max & |"""
    if op == '==' and u[0] == 'con' and v[0] == 'con':
        return con(1 if u[1] == v[1] else 0)
    if op == '+' and u[0] == 'idx' and v[0] == 'con':
        return ('idx', u[1] + s64(v[1]))
    if op == '+' and u[0] == 'con' and v[0] == 'idx':
        return ('idx', v[1] + s64(u[1]))
    if op == '-' and u[0] == 'idx' and v[0] == 'con':
        return ('idx', u[1] - s64(v[1]))
    if op in ('+', '-') and u == GL and v[0] == 'con' and ARMS['gl']:
        return GL if v[1] == 0 else TOP
    return TOP

ARMS = dict(gl=True)   # model control M3 turns arithG's gl arms off

PAR = dict(k=None)   # ParG.k, set in main (derived from the outer loop's step); model control M4 changes it

def ediv(c, k):
    """Int's `/` (Int.ediv) for a divisor k >= 0: the floor for k > 0, and 0 for k = 0 (Lean's x / 0 = 0)"""
    return 0 if k == 0 else c // k

def mopG(name, params, vs):
    """mopG (153), at k = PAR['k']"""
    k = PAR['k']
    q = (name,) + tuple(params)
    if q == ('chk', 'VIRL2.Chk.addNsw', 'VIRL2.Width.w32') and len(vs) == 2 and vs[0][0] == 'gi' and vs[1][0] == 'con':
        return ('gi', vs[0][1] + i32(vs[1][1]))
    if q == ('sext', 'VIRL2.WPair.p32_64') and len(vs) == 1 and vs[0][0] == 'gi':
        return ('gs', vs[0][1])
    if q == ('ofInt', 'VIRL2.Width.w64') and len(vs) == 1 and vs[0] == GL:
        return GL
    if q == ('ofInt', 'VIRL2.Width.w64') and len(vs) == 1 and vs[0][0] == 'con':
        return vs[0]
    if q == ('cmp', 'slt', 'w64') and len(vs) == 2 and vs[0][0] == 'gs' and vs[1] == GL:
        c = vs[0][1]
        return ('rng', False, ediv(c, k) + 1, M64) if (0 <= c and 0 < k and c % k == 0) else TOP
    return TOP

def notG(v):
    """notG (86)"""
    if v[0] == 'con':
        return con(1 - v[1])
    if v[0] == 'rng':
        return ('rng', not v[1], v[2], v[3])
    return TOP

def ev(t, env):
    """the AVG value of a printed value, the label's entry words being env"""
    k = t[0]
    if k == 'top':
        return TOP
    if k == 'num':
        return con(t[1])
    if k == 'lin':
        _, i, c, star = t
        base = env.get(i, TOP)
        if not star:
            return base if c == 0 else TOP          # 64-bit mop adds: mopG has no arm
        return arithG('+', base, con(c))           # ONE checked AOp step (an assumption: the printer folds chains)
    if k == 'nar':
        return TOP
    if k == 'mop':
        return mopG(t[1], t[2], [ev(a, env) for a in t[3]])
    if k == 'cell':
        return TOP
    if k == 'aop':
        return arithG(t[1], ev(t[2], env), ev(t[3], env))
    if k == 'not':
        return notG(ev(t[1], env))
    if k == 'cmp':
        return mopG('cmp', (t[1], t[2]), [ev(t[3], env), ev(t[4], env)])
    if k == 'aopt':
        return arithG(t[1], ev(t[2], env), ev(t[3], env))
    raise ValueError(t)

def rshow(v):
    if v[0] == 'top':
        return 'top'
    if v[0] == 'con':
        return f'con {s64(v[1])}'
    if v[0] == 'rng':
        return f'rng {str(v[1]).lower()} {v[2]} {"2^64" if v[3] == M64 else v[3]}'
    if v[0] in ('len', 'gl'):
        return v[0]
    return f'{v[0]} {v[1]}'

# ---------------------------------------------------------------- the box (StepsCheck2.lean 75-101) and the refinements
def empty(B):
    return B[1] < B[0] or B[3] < B[2]

def low(a, rx, rd, B):
    return a + rx * B[0] + rd * B[2]

def refineG(t, v, B):
    """refineG (123): Box.set false = the g interval"""
    xl, xh, yl, yh = B
    if v[0] == 'con':
        return B if v[1] == (1 if t else 0) else (1, 0, yl, yh)
    if v[0] == 'rng':
        n, a, b = v[1:]
        if t != n:
            return (max(xl, a), min(xh, b), yl, yh)
        if a <= xl:
            return (max(xl, b + 1), xh, yl, yh)
        if xh <= b:
            return (xl, min(xh, sub(a, 1)), yl, yh)
        return B
    return B

def ioff(zi, v):
    """ioff (134)"""
    if v[0] == 'idx':
        return v[1]
    if v[0] == 'con':
        return s64(v[1]) if zi else None
    return None

def goff(zi, v):
    """goff (146)"""
    if v[0] == 'gi':
        return v[1]
    if v[0] == 'con':
        return i32(v[1]) if zi else None
    return None

def ldRef(dl, zi, vl, vi, B):
    """ldRef (140): D-LOAD, and D-STORE (chkG 278 and chkLet 250 apply it at a store)"""
    c = ioff(zi, vi)
    if dl and vl == LEN and c is not None and c >= 0:
        return (B[0], B[1], max(B[2], c + 1), B[3])
    return B

def negIdx(v):
    return v[0] == 'con' and s64(v[1]) < 0

def isCon0(v):
    return v[0] == 'con' and v[1] == 0

# ---------------------------------------------------------------- claims and their entries
def entry(k, e, n, idx=0):
    """entryG (297): word n is the dispatcher's own index"""
    env = {}
    for i in range(n):
        if i == 0:
            env[i] = con(k)
        elif i == e['pI']:
            env[i] = con(0) if e['zi'] else ('gi', 0)
        elif i == e['pL']:
            env[i] = GL
        elif i == e['pi']:
            env[i] = con(0) if e['zi'] else ('idx', 0)
        elif i == e['pl']:
            env[i] = LEN
        else:
            env[i] = TOP
    env[n] = con(idx)
    return env

RULES = dict(dload=True)   # ParG.dload

def gOk(zi, vI, vL, B, l, h):
    """gOk k (223), k = PAR['k']; returns (verdict, c, c / k)"""
    k = PAR['k']
    c = goff(zi, vI)
    if c is None or vL != GL:
        return False, c, None
    if not (0 <= c and 0 < k and c % k == 0):
        return False, c, None
    q = ediv(c, k)
    return (q <= B[0] and l + q <= B[0] and B[1] <= h + q), c, q

def gcut(zi, vI):
    """gcut k (230): ((goff zi vI).getD 0 / k).toNat"""
    c = goff(zi, vI)
    return max(ediv(0 if c is None else c, PAR['k']), 0)

def dOk(zi, vi, vl, B, l, h):
    """dOk (195)"""
    c = ioff(zi, vi)
    if c is None or vl != LEN or c < 0:
        return False, c
    return (c <= B[2] and l + c <= B[2] and B[3] <= h + c), c

def walk(k, p, T, n, rules):
    """Run chkG's checks along one printed path of label k under the claim table T (every claim's a, rates and box). Returns the
    list of checks as (price, box before the node, what), and the end: ('ok',) | ('empty', at) | ('refused', why) |
    ('call', price, box, callee, gc, dc). Nothing here depends on any a: the box moves at tests, loads and stores only."""
    e = T[k]
    zi = e['zi']
    env = entry(k, e, n)
    B = e['B']
    checks, depth = [], 0
    if p['kind'] == 'refused':
        return checks, ('refused', p['text'])
    for j, it in enumerate(p['items']):
        if empty(B):
            return checks, ('empty', it['at'])
        what = f'{show_item(it)[:70]}'
        checks.append((it['at'], B, what))
        if it['kind'] == 'test':
            B = refineG(it['truth'], ev(it['val'], env), B)
        elif it['kind'] in ('load', 'store'):
            vi = ev(it['idx'], env)
            last = j == len(p['items']) - 1
            if it['kind'] == 'load' and p['kind'] == 'fault' and last:
                if depth < 1:
                    return checks, ('refused', f'FAULT at {it["at"]} outside a let-block: chkG has no negIdx arm (273), it walks on')
                if not negIdx(vi):
                    return checks, ('refused', f'FAULT at {it["at"]} on an index that is not a negative constant: {rshow(vi)}')
                return checks, ('ok',)                # chkLet 245: negIdx, after the price check
            B = ldRef(rules['dload'], zi, ev(it['len'], env), vi, B)
        elif it['kind'] == 'let':
            depth += 1
            if depth > 1:
                return checks, ('refused', f'a let-block inside a let-block at {it["at"]}: chkLet 242 refuses it')
        elif it['kind'] == 'endlet':
            depth -= 1
            if depth < 0:
                return checks, ('refused', f'a let close with no let at {it["at"]}')
    if depth != 0:
        return checks, ('refused', f'the path ends inside a let-block (depth {depth}): {p["kind"]}')
    if p['kind'] == 'fault':
        return checks, ('refused', 'a FAULT path whose last item is not its faulting load')
    if empty(B):
        return checks, ('empty', p['price'])
    checks.append((p['price'], B, f'{p["kind"].upper()} price {p["price"]}'))
    if p['kind'] == 'ret':
        return checks, ('ok',)
    # the call: chkG 280-284 and callOkG 209-221
    if p['nontail']:
        return checks, ('refused', 'a call with a frame on the stack (chkLet 252)')
    f = ev(p['f'], env)
    if f != con(0):
        return checks, ('refused', f'the callee word is {rshow(f)}, not the dispatcher (idx 0)')
    ws = {j: ev(v, env) for j, v in p['words'].items()}
    av = lambda j: ws.get(j, TOP)
    if av(0)[0] != 'con':
        return checks, ('refused', f'the label word is {rshow(av(0))}')
    k2 = av(0)[1]
    if k2 >= len(T):
        return checks, ('refused', f'label {k2} has no claim')
    e2 = T[k2]
    if p['n'] != n:
        return checks, ('refused', f'{p["n"]} words, not {n}')
    if e2['zi'] and not (zi and isCon0(av(e2['pi'])) and isCon0(av(e2['pI']))):
        return checks, ('refused', f'ziOk (190): callee {k2} is zi; caller zi={zi}, its words at {e2["pi"]}, {e2["pI"]}: '
                                   f'{rshow(av(e2["pi"]))}, {rshow(av(e2["pI"]))}')
    okg, c, q = gOk(zi, av(e2['pI']), av(e2['pL']), B, e2['B'][0], e2['B'][1])
    if not okg:
        return checks, ('refused', f'gOk (223) at the call to {k2}: its index word {e2["pI"]} reads {rshow(av(e2["pI"]))} '
                                   f'(goff {c}, k {PAR["k"]}, c/k {q}), its bound word {e2["pL"]} reads {rshow(av(e2["pL"]))}; '
                                   f'caller h in [{B[0]}, {B[1]}], callee h in [{e2["B"][0]}, {e2["B"][1]}]: needs 0 <= c, 0 < k, '
                                   f'k | c, c/k <= {B[0]}, {e2["B"][0]} + c/k <= {B[0]}, {B[1]} <= {e2["B"][1]} + c/k')
    okd, dc = dOk(zi, av(e2['pi']), av(e2['pl']), B, e2['B'][2], e2['B'][3])
    if not okd:
        return checks, ('refused', f'dOk (238) at the call to {k2}: its index word {e2["pi"]} reads {rshow(av(e2["pi"]))} '
                                   f'(ioff {dc}), its length word {e2["pl"]} reads {rshow(av(e2["pl"]))}; caller d in '
                                   f'[{B[2]}, {B[3]}], callee d in [{e2["B"][2]}, {e2["B"][3]}]')
    return checks, ('call', p['price'], B, k2, gcut(zi, av(e2['pI'])), max(dc, 0))

def requirements(k, p, T, A, n, rules, w=None):
    """the least a_k each check of the path asks for (CHECK, and fitsG at the four corners), given the callees' a. A refused path
    still asks for its checks before the refusal (chkG evaluates them first); no a mends the refusal itself."""
    checks, end = w if w is not None else walk(k, p, T, n, rules)
    e = T[k]
    req = [s - e['rx'] * B[0] - e['rd'] * B[2] for s, B, _ in checks]
    if end[0] == 'refused':
        return max([0] + req), end
    if end[0] == 'call':
        _, s, B, k2, gc, dc = end
        e2 = T[k2]
        for X in (B[0], B[1]):
            for D in (B[2], B[3]):
                req.append(s + A[k2] + e2['rx'] * sub(X, gc) + e2['rd'] * sub(D, dc) - e['rx'] * X - e['rd'] * D)
    return max([0] + req), end

def accepts(k, p, T, A, n, rules, w=None):
    """chkG's verdict on one path with the table as written: None, or the first check that fails"""
    checks, end = w if w is not None else walk(k, p, T, n, rules)
    e = T[k]
    for s, B, what in checks:
        if not s <= low(A[k], e['rx'], e['rd'], B):
            return f'CHECK at {what}: price {s} > low {low(A[k], e["rx"], e["rd"], B)} (box {B})'
    if end[0] == 'refused':
        return end[1]
    if end[0] == 'call':
        _, s, B, k2, gc, dc = end
        e2 = T[k2]
        for X in (B[0], B[1]):
            for D in (B[2], B[3]):
                lhs = s + A[k2] + e2['rx'] * sub(X, gc) + e2['rd'] * sub(D, dc)
                rhs = A[k] + e['rx'] * X + e['rd'] * D
                if not lhs <= rhs:
                    return f'fitsG (204) at corner ({X}, {D}) of the call to {k2}: {lhs} > {rhs}'
    return None

def walks(labels, T, n, rules):
    """every path's walk under T: it does not depend on any a or rate, so it is computed once"""
    return {(k, j): walk(k, p, T, n, rules) for k in T for j, p in enumerate(labels[k])}

def least_a(labels, T, n, rules, iters=400, start=None, W=None):
    W = W if W is not None else walks(labels, T, n, rules)
    A = dict(start) if start else {k: 0 for k in T}
    for it in range(iters):
        changed = False
        for k in T:
            for j, p in enumerate(labels[k]):
                r, _ = requirements(k, p, T, A, n, rules, W[(k, j)])
                if r is not None and r > A[k]:
                    A[k] = r
                    changed = True
        if not changed:
            return A, it
    return None, iters

# ---------------------------------------------------------------- the graph and the design
def calls_of(labels):
    E = {}
    for k, ps in labels.items():
        for p in ps:
            if p['kind'] == 'call' and p['to'][0] == 'num':
                E.setdefault(k, set()).add(p['to'][1])
    return E

def reach(E, src):
    seen, todo = set(), [src]
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        todo.extend(E.get(x, ()))
    return seen

def can_reach(E, nodes, targets):
    return {k for k in nodes if reach(E, k) & set(targets)}

def simple_cycles_through(E, h, allowed):
    out = []
    def go(x, path):
        for y in sorted(E.get(x, ())):
            if y == h:
                out.append(path + [h])
            elif y in allowed and y not in path:
                go(y, path + [y])
    go(h, [h])
    return out

def main():
    log = sys.argv[1]
    outp = sys.argv[2] if len(sys.argv) > 2 else None
    mainp, labels, rt = parse_log(log)
    say(f'dn_claims.py on {log} (StepsCheckG.lean modelled; see the docstring for each rule\'s line)')
    say(f'parser control: {rt[0]} of {rt[1]} printed item lists and word lists read back byte-equal from the parsed values')
    if rt[0] != rt[1]:
        raise SystemExit('the parser does not read the log back')
    E = calls_of(labels)
    R = reach(E, 0)
    last = max(R)
    n = mainp['n']
    say(f'main: price {mainp["price"]}, f={show(mainp["f"])}, {n} words: {mainp["text"]}')
    say(f'labels reached from 0: {len(R)} ({min(R)}..{last}); the table has a claim for each of 0..{last}')
    allp = [p for k in range(last + 1) for p in labels[k]]
    say(f'paths in 0..{last}: {len(allp)} (call {sum(p["kind"] == "call" for p in allp)}, ret {sum(p["kind"] == "ret" for p in allp)}, '
        f'fault {sum(p["kind"] == "fault" for p in allp)}, refused/dead {sum(p["kind"] == "refused" for p in allp)}, '
        f'non-tail {sum(p.get("nontail", False) for p in allp)})')
    # -- the tracked words, read from the code
    # the outer loop's head: the one label whose test is G-TEST's form, slt.w64 of a sign-extended word against ofInt.w64 of a word
    heads = {(k, show(it['val'])): it['val'] for k in range(last + 1) for p in labels[k] for it in p['items'] if it['kind'] == 'test'
             and it['val'][0] == 'cmp' and it['val'][1:3] == ('slt', 'w64') and it['val'][3][0] == 'mop' and it['val'][3][1] == 'sext'}
    assert len(heads) == 1, heads
    (head, _), cmp7 = next(iter(heads.items()))
    pI = cmp7[3][3][0][1]          # <sext.p32_64 wI>
    pL = cmp7[4][3][0][1]          # <ofInt.w64 wL*>
    st = {(show(it['idx']), show(it['len'])) for p in allp for it in p['items'] if it['kind'] == 'store'}
    assert len(st) == 1, st
    (si, sl), = st
    pi, pl = int(si[1:]), int(sl[1:])
    say(f'tracked words: h = toNat (cdiv (w{pL}.toInt - I32 w{pI}) k) from label {head}\'s test {show(cmp7)}; d = toNat (w{pl}.toInt - w{pi}.toInt) '
        f'from every store (index {si}, length {sl}: {sum(it["kind"] == "store" for p in allp for it in p["items"])} store items)')
    # -- zi: label 0 (MAIN passes con 0 at both index places), and every label all of whose callers are zi and pass 0 or the word itself
    Z = {0}
    callers = {}
    for k in range(last + 1):
        for p in labels[k]:
            if p['kind'] == 'call':
                callers.setdefault(p['to'][1], []).append((k, p))
    changed = True
    while changed:
        changed = False
        for k in range(1, last + 1):
            if k in Z or k not in callers:
                continue
            ok = all(j in Z and all(show(p['words'].get(w, TOP)) in ('0', f'w{w}') for w in (pI, pi)) for j, p in callers[k])
            if ok:
                Z.add(k)
                changed = True
    # -- pL per label: 7 from the test; a caller passing w<m> at a callee's bound place has its bound at m
    PL = {k: pL for k in range(last + 1)}
    for _ in range(last + 2):
        for k2, cs in callers.items():
            for j, p in cs:
                v = p['words'].get(PL[k2], TOP)
                if v[0] == 'lin' and v[2] == 0 and not v[3] and v[1] != PL[j]:
                    if j != 0 and j not in Z:
                        raise SystemExit(f'label {j} passes the bound from word {v[1]}, not {PL[j]}')
                    PL[j] = v[1]
    say(f'zi labels (both indexes 0 at entry; derived from the calls): {sorted(Z)}; the bound word: '
        + ', '.join(f'{k}: w{PL[k]}' for k in sorted(PL) if PL[k] != pL) + f', every other label w{pL}')
    # -- k: the outer loop's step on I, read from the calls into the loop's head (G-MOP keeps the raw offset; gOk divides it by k)
    PAR['k'] = 1
    T0 = {k: dict(pI=pI, pL=PL[k], pi=pi, pl=pl, zi=k in Z, rx=0, rd=0, B=(0, M64, 0, M64)) for k in range(last + 1)}
    scc = sorted(k for k in reach(E, head) if head in reach(E, k))
    steps = set()
    for j in scc:
        for p in labels[j]:
            if p['kind'] == 'call' and p['to'] == ('num', head):
                c = goff(T0[j]['zi'], ev(p['words'].get(T0[head]['pI'], TOP), entry(j, T0[j], n)))
                if c:
                    steps.add(c)
    K = 0
    for c in steps:
        K = math.gcd(K, c)
    PAR['k'] = K
    say(f'k (ParG.k): the steps on I at the calls into label {head} from its class: {sorted(steps)}; k = their gcd = {K}')
    # -- rates: the copy loop (a cycle that avoids the outer head) and the outer trips (simple cycles through it)
    def edge_cost(k, k2, T, rd):
        best = None
        for p in labels[k]:
            if p['kind'] != 'call' or p['to'] != ('num', k2):
                continue
            env = entry(k, T[k], n)
            gc = goff(T[k]['zi'], ev(p['words'].get(T[k2]['pI'], TOP), env))
            dc = ioff(T[k]['zi'], ev(p['words'].get(T[k2]['pi'], TOP), env))
            v = (p['price'] - rd * (dc or 0), p['price'], ediv(gc or 0, K), dc or 0)
            best = v if best is None or v[0] > best[0] else best
        return best
    inner_nodes = sorted(reach(E, head) - {head})
    Ei = {k: {x for x in E.get(k, ()) if x != head} for k in inner_nodes}
    inner = None
    for h in inner_nodes:
        for cyc in simple_cycles_through(Ei, h, set(inner_nodes)):
            cost = [edge_cost(a, b, T0, 0) for a, b in zip(cyc, cyc[1:])]
            tot, dcut = sum(c[1] for c in cost), sum(c[3] for c in cost)
            if dcut > 0 and (inner is None or tot > inner[1]):
                inner = (cyc, tot, dcut, [c[1] for c in cost])
    rd = -(-inner[1] // inner[2])
    say(f'the copy loop: {" -> ".join(map(str, inner[0]))}, worst prices {" + ".join(map(str, inner[3]))} = {inner[1]}, d down by '
        f'{inner[2]}: rd = {rd} (one trip per unit of d)')
    cycles = simple_cycles_through(E, head, set(scc))
    worst = None
    for cyc in cycles:
        cost = [edge_cost(a, b, T0, rd) for a, b in zip(cyc, cyc[1:])]
        net, hcut = sum(c[0] for c in cost), sum(c[2] for c in cost)
        if worst is None or net > worst[1]:
            worst = (cyc, net, hcut, sum(c[1] for c in cost), sum(c[3] for c in cost))
    rx = -(-worst[1] // worst[2])
    say(f'the outer loop: the class {scc} ({len(scc)} labels), {len(cycles)} simple cycles through label {head}; the worst, net of rd '
        f'per cell stored: {" -> ".join(map(str, worst[0]))}, price {worst[3]} less {rd} x {worst[4]} = {worst[1]}; h down by '
        f'{worst[2]} per trip (the step {sorted(steps)} / k): rx = ceil({worst[1]} / {worst[2]}) = {rx} per unit of h '
        f'(h = ceil((L - I) / {K}): about {rx / K:.1f} per unit of L)')
    # -- the design: rates where a label can reach the loop (rx) or a store (rd); h boxes from the checker's own refinements
    up7 = can_reach(E, range(last + 1), [head])
    upd = can_reach(E, range(last + 1), [k for k in range(last + 1) for p in labels[k] for it in p['items'] if it['kind'] == 'store'])
    T = {k: dict(T0[k], rx=rx if k in up7 else 0, rd=rd if k in upd else 0) for k in T0}
    # the h interval each label can be entered with (unions over its callers' boxes after their refinements, less the call's c/k),
    # from label 0 at [0, 2^64]; a label with rx = 0 keeps the full box
    G = {k: None for k in T}
    G[0] = (0, M64)
    for _ in range(4 * (last + 1)):
        moved = False
        for k in range(last + 1):
            if G[k] is None:
                continue
            Tk = dict(T)
            Tk[k] = dict(T[k], B=(G[k][0], G[k][1], 0, M64))
            for p in labels[k]:
                if p['kind'] != 'call':
                    continue
                checks, end = walk(k, p, Tk, n, RULES)
                if end[0] != 'call':
                    continue
                _, s, B, k2, gc, dc = end
                iv = (sub(B[0], gc), sub(B[1], gc))
                old = G[k2]
                G[k2] = iv if old is None else (min(old[0], iv[0]), max(old[1], iv[1]))
                moved |= G[k2] != old
        if not moved:
            break
    for k in T:
        if T[k]['rx'] > 0 and G[k] is not None:
            T[k]['B'] = (G[k][0], G[k][1], 0, M64)
    say(f'rx > 0 at {sorted(up7)}; rd > 0 at {sorted(upd)}; h boxes: '
        + ', '.join(f'{k}: [{T[k]["B"][0]}, {"2^64" if T[k]["B"][1] == M64 else T[k]["B"][1]}]' for k in sorted(T)
                    if T[k]['B'][:2] != (0, M64)) + '; every other box, and every d box, [0, 2^64]')
    # -- the claims: least a by the checker's rules
    W = walks(labels, T, n, RULES)
    A, its = least_a(labels, T, n, RULES, W=W)
    if A is None:
        raise SystemExit('no fixpoint with the checker\'s rules')
    say(f'least a: a fixpoint in {its} rounds')
    say('')
    say('per label, chkG with the table as written (label: pI, pL, pi, pl, zi, a, rx, rd, h box, d box: verdict):')
    fails = {}
    for k in sorted(T):
        e = T[k]
        bad = None
        for j, p in enumerate(labels[k]):
            r = accepts(k, p, T, A, n, RULES, W[(k, j)])
            if r is not None:
                bad = (j, p, r)
                break
        verdict = 'PASS' if bad is None else (f'FAIL path {bad[0]} ({bad[1]["kind"].upper()} '
                                              f'{"to " + show(bad[1]["to"]) + " " if bad[1]["kind"] == "call" else ""}'
                                              f'price {bad[1].get("price")}): {bad[2]}')
        if bad is not None:
            fails[k] = verdict
        b = e['B']
        say(f'  {k}: {e["pI"]}, {e["pL"]}, {e["pi"]}, {e["pl"]}, {str(e["zi"]).lower()}, {A[k]}, {e["rx"]}, {e["rd"]}, '
            f'[{b[0]}, {"2^64" if b[1] == M64 else b[1]}], [{b[2]}, {"2^64" if b[3] == M64 else b[3]}]: {verdict}')
    say(f'labels that pass: {len(T) - len(fails)} of {len(T)}; that fail: {sorted(fails)}')
    # what sets each a: the binding requirement (an interior CHECK at a test, load, store or let bracket; the path's end; or a call's fit)
    bind = {}
    for k in sorted(T):
        e = T[k]
        best = None
        for j, p in enumerate(labels[k]):
            checks, end = W[(k, j)]
            interior = checks[:-1] if end[0] in ('call', 'ok') and checks and checks[-1][2].startswith(('CALL', 'RET')) else checks
            for s, B, what in interior:
                r = s - e['rx'] * B[0] - e['rd'] * B[2]
                if best is None or r > best[0]:
                    best = (r, f'CHECK at {what}', j)
            r, _ = requirements(k, p, T, A, n, RULES, W[(k, j)])
            tail = r if r is not None else 0
            r_int = max([0] + [s - e['rx'] * B[0] - e['rd'] * B[2] for s, B, _ in interior])
            if tail > r_int and (best is None or tail > best[0]):
                best = (tail, f'the end of path {j} ({p["kind"].upper()}{" to " + show(p["to"]) if p["kind"] == "call" else ""})', j)
        bind[k] = best
    say('')
    # -- h on the outer loop: what the step asks of gOk and what the test gives
    say(f'h on the outer loop (k = {K}):')
    refs = []
    for k in scc:
        for p in labels[k]:
            env = entry(k, T[k], n)
            for it in p['items']:
                if it['kind'] == 'test':
                    v = ev(it['val'], env)
                    if v[0] == 'rng':
                        refs.append((k, it['truth'], rshow(v), it['at']))
    say(f'  tests whose value is a range of h (G-TEST; the only thing that raises h\'s low end): {sorted(set(refs))}')
    cuts = {}
    for k in scc:
        for p in labels[k]:
            if p['kind'] == 'call' and p['to'][1] in scc:
                env = entry(k, T[k], n)
                cuts[(k, p['to'][1])] = goff(T[k]['zi'], ev(p['words'].get(T[p['to'][1]]['pI'], TOP), env))
    say(f'  I\'s offset (goff) on the class\'s calls, where not 0: '
        f'{{{", ".join(f"{a}->{b}: c {c}, c/k {ediv(c, K)}" for (a, b), c in sorted(cuts.items()) if c)}}}')
    for (a, b) in [(a, b) for (a, b), c in cuts.items() if c and c > 0]:
        q = ediv(cuts[(a, b)], K)
        rows = []
        for x7 in range(0, 4):
            U = {k: None for k in scc}
            U[b] = x7
            for _ in range(len(scc) + 2):
                for k in scc:
                    if U[k] is None:
                        continue
                    for p in labels[k]:
                        if p['kind'] != 'call' or p['to'][1] not in scc or p['to'][1] == b:
                            continue
                        env = entry(k, T[k], n)
                        B = (U[k], M64, 0, M64)
                        for it in p['items']:
                            if it['kind'] == 'test':
                                B = refineG(it['truth'], ev(it['val'], env), B)
                        k2 = p['to'][1]
                        hi = sub(B[0], ediv(cuts.get((k, k2)) or 0, K)) if not empty(B) else None
                        if hi is not None:
                            U[k2] = hi if U[k2] is None else min(U[k2], hi)
            rows.append(f'x{b}={x7}: x{a} <= {U[a]}, gOk asks x{a} >= {x7 + q}{" (holds)" if U[a] >= x7 + q else ""}')
        say(f'  the call {a} -> {b} lowers h by c/k = {q}; with label {b}\'s low end x{b}: ' + '; '.join(rows))
    say('')
    # -- model controls: each changes one arm, rate, k or a (the rest of the table kept); each must move the verdict
    def refused_with(T1, A1=None, rules1=RULES):
        A1 = A if A1 is None else A1
        return sorted({k for k in T1 for p in labels[k] if accepts(k, p, T1, A1, n, rules1) is not None})
    withd = [k for k in T if T[k]['rd'] > 0]
    withx = [k for k in T if T[k]['rx'] > 0]
    ctl = []
    ctl.append(('M1', 'dload', 'false', 'the checker without D-LOAD and D-STORE (ParG.dload false)',
                refused_with(T, rules1=dict(RULES, dload=False))))
    ctl.append(('M2', 'rd', f'{rd - 1} {withd}', f'rd {rd} -> {rd - 1} at labels {withd}',
                refused_with({k: dict(T[k], rd=rd - 1 if k in withd else 0) for k in T})))
    ctl.append(('M5', 'rx', f'{rx - 1} {withx}', f'rx {rx} -> {rx - 1} at labels {withx}',
                refused_with({k: dict(T[k], rx=rx - 1 if k in withx else 0) for k in T})))
    PAR['k'] = 1
    ctl.append(('M4', 'k', '1', f'k {K} -> 1 (ParG.k: h is the old g; the step {sorted(steps)} overshoots the test)', refused_with(T)))
    PAR['k'] = K
    cands = [k for k in sorted(T) if bind[k] and bind[k][1].startswith('CHECK') and A[k] > 0]
    pick = ([k for k in cands if k in scc] or cands or [None])[0]
    if pick is not None:
        A6 = dict(A)
        A6[pick] = A[pick] - 1
        ctl.append(('M6', 'a', f'{pick} {A[pick] - 1}', f'the a of label {pick} one less ({A[pick]} -> {A[pick] - 1}): its a is set by the '
                    f'{bind[pick][1]} (path {bind[pick][2]}), so only CHECK refuses it', refused_with(T, A6)))
    ARMS['gl'] = False
    ctl.append(('M3', 'model-only', '-', 'arithG without its gl arms (131: 136-137; label 7 reads `w7*` as top; a rule, not a field: '
                'no Lean control without a checker edit)', refused_with(T)))
    ARMS['gl'] = True
    for cid, kind, arg, what, refused in ctl:
        say(f'model control {cid} | {kind} {arg} | {what} | refused {refused}')
    say(f'labels whose a is set by an interior CHECK (not by a call\'s fit or the path\'s end): {cands}')
    say('')
    # -- the start (startG 1265, boundG 1251)
    e0 = T[0]
    lj = [v[1] - 100 for j, v in mainp['words'].items() if j == e0['pl'] and v[0] == 'lin' and v[1] >= 100 and v[2] == 0 and not v[3]]
    mws = {j: (LEN if (v[0] == 'lin' and lj and v[1] == 100 + lj[0] and v[2] == 0 and not v[3]) else ev(v, {}))
           for j, v in mainp['words'].items()}
    vL, vl = mws.get(e0['pL'], TOP), mws.get(e0['pl'], TOP)
    vI, vi = mws.get(e0['pI'], TOP), mws.get(e0['pi'], TOP)
    bound = ('gl' if vL == GL else ('con', vL[1]) if vL[0] == 'con' else None)
    n0 = len({v[1] for v in mainp['words'].values() if v[0] == 'lin' and v[1] >= 100})
    start_ok = (bound is not None and vl == LEN and isCon0(vI) and isCon0(vi) and ev(mainp['f'], {}) == con(0)
                and len(mainp['words']) <= n and mainp['n'] == n and mws.get(0) == con(0))
    say(f'the start (startG 1265): MAIN calls f={show(mainp["f"])} at label {show(mainp["words"][0])} with {mainp["n"]} words, price '
        f'{mainp["price"]}; label 0\'s index places w{e0["pI"]}, w{e0["pi"]}: {rshow(vI)}, {rshow(vi)}; its length place w{e0["pl"]}: '
        f'{show(mainp["words"].get(e0["pl"], TOP))} = the main code\'s word {lj[0] if lj else "?"} (`.len` with lj = {lj[0] if lj else "?"}); '
        f'its bound place w{e0["pL"]}: {show(mainp["words"].get(e0["pL"], TOP))}, read by boundG as {rshow(vL)}')
    if start_ok:
        say(f'START: ACCEPTED: startG {n0} {lj[0]} {n0} = some ({mainp["price"]}, 0, '
            f'{"none" if bound == "gl" else "some <the constant at word " + str(e0["pL"]) + ">"}) (lL = {n0}: no main word is the '
            f'bound; MAIN passes the constant, printed {show(mainp["words"].get(e0["pL"], TOP))} at en = src = space = 0: the program\'s '
            f'`en`, `.const (.int en)` in dnState, TypedDn.lean)')
    else:
        say('START: REFUSED')
    a0 = A[0]
    say(f'word program: {mainp["price"]} + {a0} + {e0["rx"]} h + {e0["rd"]} d = {mainp["price"] + a0} + {e0["rx"]} h + {e0["rd"]} d, '
        f'h = toNat (cdiv L.toInt {K}) at L = the constant (en: h = ceil(en / {K}) for 0 <= en), d = toNat (the length word) '
        f'(the main code\'s word {lj[0] if lj else "?"}: the driver\'s Ld)')
    say(f'machine (+3, s3_refines_n): {mainp["price"] + a0 + 3} + {e0["rx"]} * ceil(en / {K}) + {e0["rd"]} * Ld')
    say('')
    say('assumptions in the reading of the printer (each could make Lean disagree with this model):')
    say('  `wI+c*` taken as ONE checked AOp add/sub of c (a chain with a 64-bit mop step in it reads top in AVG, and the printer keeps *);')
    say('  `wI` taken as the word unchanged (a 64-bit mop add of 0 would print the same and read top);')
    say(f'  `w{pL}*` at label {head} taken as `w{pL} + 0` with the word on the LEFT (arithG has no `con + gl` arm);')
    say('  MAIN\'s bound word evaluates to a `.con` (the printer shows a number there; startG needs `.con` or `.gl`).')
    say('')
    say('claims table for Lean (label: pI, pL, pi, pl, zi, a, rx, rd, xl, xh, yl, yh):')
    for k in sorted(T):
        e = T[k]
        b = e['B']
        say(f'  {k}: {e["pI"]}, {e["pL"]}, {e["pi"]}, {e["pl"]}, {str(e["zi"]).lower()}, {A[k]}, {e["rx"]}, {e["rd"]}, '
            f'{b[0]}, {b[1]}, {b[2]}, {b[3]}')
    say(f'ParG for Lean: nt 1, idx 0, n {n}, dload true, k {K}; startG n0 {n0}, lj {lj[0] if lj else "?"}, lL {n0}; main price '
        f'{mainp["price"]}; bound word {e0["pL"]}')
    ok = not fails and start_ok
    say(f'verdict: {"EVERY LABEL PASSES" if not fails else f"{len(fails)} LABEL(S) FAIL: {sorted(fails)}"}; start '
        f'{"accepted" if start_ok else "REFUSED"}')
    if outp:
        with open(outp, 'w', encoding='utf-8') as fh:
            fh.write('\n'.join(OUT) + '\n')
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
