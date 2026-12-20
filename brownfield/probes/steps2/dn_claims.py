#!/usr/bin/env python3
"""STATUS-vir row 1010 (PRICE-STEPS-DN, arm C's instance, BEFORE any Lean of it): from the log of probes/steps2/DnPaths.lean (fourth
version: op names, let-blocks, FAULT leaves), derive a claim for every label of dn_expand's dispatcher by modelling
Brownfield/StepsCheckG.lean's `chkG` as the Lean code does, re-check every claim against every printed path, and read the start from
MAIN's lead as `startG` does. Nothing is typed from the code: words, prices, tests, loads, stores and calls come from the log; the
rates are derived from the loops' prices.

The model, each rule named by the Lean definition it copies (StepsCheckG.lean line; Box in StepsCheck2.lean):
  AVG values          `AVG` (64): top, con w, rng n a b, idx c, len, gi c, gs c, gl.
  entry words         `entryG` (297): word 0 = con k; pI = gi 0 (con 0 if zi); pL = gl; pi = idx 0 (con 0 if zi); pl = len; else top.
  AOps                `arithG` (92): eq con con; add idx con / con idx; sub idx con; add/sub gl (con 0) = gl; all else top.
  mops                `mopG` (114): chk.addNsw.w32 [gi c, con k] = gi (c + I32 k); sext.p32_64 [gi c] = gs c; ofInt.w64 [gl] = gl,
                      [con c] = con c; cmp.slt.w64 [gs c, gl] = rng false (c+1) 2^64 if c >= 0; all else top.
  bnot                `notG` (86).  a loaded cell: top (chkG's load pushes `.top`, 275).
  tests               `refineG` (123) on the test's value; the check before it at the box BEFORE the test (chkG 285-288).
  loads, stores       `ldRef` (140) with `ioff` (134): D-LOAD and D-STORE, the same rule (chkG 273-279, chkLet 243-251).
  let-blocks          chkG's letE (267-272): a first part that is not a `ret` is checked by `chkLet` (234) at s + 7; inside it a
                      `ret` checks and hands on (237), a nested non-ret letE is REFUSED (242), an app is refused (252), a load at a
                      negative constant (`negIdx`, 224) is a FAULT leaf, accepted after its own price check (245).
  calls               `callOkG` (209): the label word a constant k with an entry; the word count n; `ziOk` (190); `gOk` (181) with
                      `goff` (146); `dOk` (195) with `ioff`; `fitsG` (204) at the four corners with `gcut` (187) / `dcut` (201).
  CHECK               at every node `B.empty || price <= low a rx rd B` (Box.empty, low: StepsCheck2 93, 101). The printer prints the
                      price at every test, load, store, let bracket and path end; a node it does not print (a mop, a letE whose first
                      part is a ret) sits between two printed ones with no box change, so its check is implied by the next printed one.
  the start           `startG` (1194) over `leadG` (1178) and `mainG` (1189).
How the printer's names map to AVG (the risky part; each assumption is printed again in the output):
  `wI` is the entry word I unchanged; `wI+c*` is ONE checked AOp add/sub of c (the printer folds a chain and keeps `*` if any step was an
  AOp); `wI+c` with c != 0 and no `*` came through 64-bit mop adds, which mopG reads as top; `wI+c~32` is a 32-bit add/sub, top.
usage (from brownfield/): python3 -I -B probes/steps2/dn_claims.py logs/bf-1238.log [probes/steps2/dn_claims.out]
Exit 0 iff every label passes; the start's verdict is printed beside the labels' (a refused start is reported, not counted).
"""
import re, sys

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

def mopG(name, params, vs):
    """mopG (114)"""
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
        return ('rng', False, vs[0][1] + 1, M64) if vs[0][1] >= 0 else TOP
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

RULES = dict(dload=True, gtrunc=False)   # gtrunc: NOT THE CHECKER (the end of the output prices a fix with it)

def gOk(zi, vI, vL, B, l, h, rules):
    """gOk (181); with rules['gtrunc'] (NOT StepsCheckG) the callee's g is g - c truncated at 0, and c <= B.xl is not asked"""
    c = goff(zi, vI)
    if c is None or vL != GL or c < 0:
        return False, c
    if rules['gtrunc']:
        return (l <= sub(B[0], c) and sub(B[1], c) <= h), c
    return (c <= B[0] and l + c <= B[0] and B[1] <= h + c), c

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
    okg, gc = gOk(zi, av(e2['pI']), av(e2['pL']), B, e2['B'][0], e2['B'][1], rules)
    if not okg:
        return checks, ('refused', f'gOk (181) at the call to {k2}: its index word {e2["pI"]} reads {rshow(av(e2["pI"]))} '
                                   f'(goff {gc}), its bound word {e2["pL"]} reads {rshow(av(e2["pL"]))}; caller g in [{B[0]}, '
                                   f'{B[1]}], callee g in [{e2["B"][0]}, {e2["B"][1]}]: needs 0 <= c, c <= {B[0]}, '
                                   f'{e2["B"][0]} + c <= {B[0]}, {B[1]} <= {e2["B"][1]} + c')
    okd, dc = dOk(zi, av(e2['pi']), av(e2['pl']), B, e2['B'][2], e2['B'][3])
    if not okd:
        return checks, ('refused', f'dOk (195) at the call to {k2}: its index word {e2["pi"]} reads {rshow(av(e2["pi"]))} '
                                   f'(ioff {dc}), its length word {e2["pl"]} reads {rshow(av(e2["pl"]))}; caller d in '
                                   f'[{B[2]}, {B[3]}], callee d in [{e2["B"][2]}, {e2["B"][3]}]')
    return checks, ('call', p['price'], B, k2, max(gc, 0), max(dc, 0))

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
    t7 = [it['val'] for p in labels[7] for it in p['items'] if it['kind'] == 'test']
    loops = [v for v in t7 if v[0] == 'cmp' and v[1] == 'slt' and v[2] == 'w64']
    assert len(loops) == 2 and loops[0] == loops[1], loops
    cmp7 = loops[0]
    pI = cmp7[3][3][0][1]          # <sext.p32_64 wI>
    pL = cmp7[4][3][0][1]          # <ofInt.w64 wL*>
    st = {(show(it['idx']), show(it['len'])) for p in allp for it in p['items'] if it['kind'] == 'store'}
    assert len(st) == 1, st
    (si, sl), = st
    pi, pl = int(si[1:]), int(sl[1:])
    say(f'tracked words: g = toNat (w{pL}.toInt - I32 w{pI}) from label 7\'s test {show(cmp7)}; d = toNat (w{pl}.toInt - w{pi}.toInt) '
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
    # -- rates: the copy loop (a cycle that avoids the outer head) and the outer trips (simple cycles through it)
    head = 7
    T0 = {k: dict(pI=pI, pL=PL[k], pi=pi, pl=pl, zi=k in Z, rx=0, rd=0, B=(0, M64, 0, M64)) for k in range(last + 1)}
    def edge_cost(k, k2, T, rd):
        best = None
        for p in labels[k]:
            if p['kind'] != 'call' or p['to'] != ('num', k2):
                continue
            env = entry(k, T[k], n)
            gc = goff(T[k]['zi'], ev(p['words'].get(T[k2]['pI'], TOP), env))
            dc = ioff(T[k]['zi'], ev(p['words'].get(T[k2]['pi'], TOP), env))
            v = (p['price'] - rd * (dc or 0), p['price'], gc or 0, dc or 0)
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
        f'{inner[2]}: rd = {rd}')
    scc = sorted(k for k in reach(E, head) if head in reach(E, k))
    cycles = simple_cycles_through(E, head, set(scc))
    worst = None
    for cyc in cycles:
        cost = [edge_cost(a, b, T0, rd) for a, b in zip(cyc, cyc[1:])]
        net, gcut = sum(c[0] for c in cost), sum(c[2] for c in cost)
        if worst is None or net > worst[1]:
            worst = (cyc, net, gcut, sum(c[1] for c in cost), sum(c[3] for c in cost))
    gstep = worst[2]
    rx_full = worst[1]
    rx = -(-rx_full // gstep)
    say(f'the outer loop: the class {scc} ({len(scc)} labels), {len(cycles)} simple cycles through label {head}; the worst, net of rd '
        f'per cell stored: {" -> ".join(map(str, worst[0]))}, price {worst[3]} less {rd} x {worst[4]} = {worst[1]}; g down by {gstep} '
        f'per trip (G-MOP at the back edge): rx = ceil({worst[1]} / {gstep}) = {rx}')
    # -- the design: rates where a label can reach the loop (rx) or a store (rd); g boxes from the checker's own refinements
    up7 = can_reach(E, range(last + 1), [head])
    upd = can_reach(E, range(last + 1), [k for k in range(last + 1) for p in labels[k] for it in p['items'] if it['kind'] == 'store'])
    T = {k: dict(T0[k], rx=rx if k in up7 else 0, rd=rd if k in upd else 0) for k in T0}
    # g interval each label can be entered with (unions over its callers' boxes after their refinements, shifted by the call's c),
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
                checks, end = walk(k, p, Tk, n, dict(RULES, gtrunc=True))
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
    say(f'rx > 0 at {sorted(up7)}; rd > 0 at {sorted(upd)}; g boxes: '
        + ', '.join(f'{k}: [{T[k]["B"][0]}, {"2^64" if T[k]["B"][1] == M64 else T[k]["B"][1]}]' for k in sorted(T)
                    if T[k]['B'][:2] != (0, M64)) + '; every other box, and every d box, [0, 2^64]')
    # -- the claims: least a by the checker's rules; a refused path asks nothing of a (no a can mend it) and fails its label
    A, its = least_a(labels, T, n, RULES)
    if A is None:
        raise SystemExit('no fixpoint with the checker\'s rules')
    say(f'least a: a fixpoint in {its} rounds')
    say('')
    say('per label, chkG with the table as written (label: pI, pL, pi, pl, zi, a, rx, rd, g box, d box: verdict):')
    fails = {}
    for k in sorted(T):
        e = T[k]
        bad = None
        for j, p in enumerate(labels[k]):
            r = accepts(k, p, T, A, n, RULES)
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
    # model controls: each changes one arm or rate (the a above kept) and must move the verdict; a model that cannot fail proves nothing
    def refused_with(T1, rules1):
        return sorted({k for k in T1 for p in labels[k] if accepts(k, p, T1, A, n, rules1) is not None})
    withd = [k for k in T if T[k]['rd'] > 0]
    say(f'model control M1, D-LOAD/D-STORE off (ParG.dload false): labels refused {refused_with(T, dict(RULES, dload=False))}')
    say(f'model control M2, rd {rd} -> {rd - 1} at {len(withd)} labels: labels refused '
        f'{refused_with({k: dict(T[k], rd=rd - 1 if k in withd else 0) for k in T}, RULES)}')
    ARMS['gl'] = False
    say(f'model control M3, arithG without its gl arms (97-98; label 7 reads `w7*` as top): labels refused {refused_with(T, RULES)}')
    ARMS['gl'] = True
    say('')
    # -- why no claim can mend a failing outer-loop call: where g's low end can come from (the checker's own rules)
    say('g on the outer loop, read from the model (every claim table, not only this one):')
    refs = []
    for k in scc:
        for p in labels[k]:
            env = entry(k, T[k], n)
            for it in p['items']:
                if it['kind'] == 'test':
                    v = ev(it['val'], env)
                    if v[0] == 'rng':
                        refs.append((k, it['truth'], rshow(v), it['at']))
    say(f'  tests whose value is a range of g (the only thing that raises g\'s low end): {sorted(set(refs))}')
    cuts = {}
    for k in scc:
        for p in labels[k]:
            if p['kind'] == 'call' and p['to'][1] in scc:
                env = entry(k, T[k], n)
                c = goff(T[k]['zi'], ev(p['words'].get(T[p['to'][1]]['pI'], TOP), env))
                cuts[(k, p['to'][1])] = c
    say(f'  g\'s index offset (goff) on the class\'s calls, where not 0: {{{", ".join(f"{a}->{b}: {c}" for (a, b), c in sorted(cuts.items()) if c != 0)}}}')
    back = [(a, b) for (a, b), c in cuts.items() if c and c > 0]
    for (a, b) in back:
        rows = []
        for x7 in range(0, 6):
            # the greatest low end label a's box can have when label b's is x7: down every chain from b, the box low end is
            # at most the caller's after its refinements (gOk: l + 0 <= B.xl); only the tests listed above refine it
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
                        hi = sub(B[0], cuts.get((k, k2)) or 0) if not empty(B) else None
                        if hi is not None:
                            U[k2] = hi if U[k2] is None else min(U[k2], hi)
            rows.append(f'x{b}={x7}: x{a} <= {U[a]}, gOk asks x{a} >= {x7 + cuts[(a, b)]}')
        say(f'  the call {a} -> {b} cuts g by {cuts[(a, b)]}; gOk (181) asks c <= the caller\'s g low end and (callee low end) + c <= it. '
            f'With label {b}\'s low end x{b}: ' + '; '.join(rows))
        say(f'  => in StepsCheckG as written NO claim table passes every label of the class: with the boxes its callers allow, the '
            f'low end at {a} is at most max(x{b}, 1) and gOk asks x{b} + {cuts[(a, b)]} (a box at {a} raised past its callers\' '
            f'moves the refusal to the call into {a}). The rates do not enter gOk.')
    say('')
    # -- the start (startG 1194)
    e0 = T[0]
    own = sorted({v[1] for v in mainp['words'].values() if v[0] == 'lin' and v[1] >= 100})
    lj = [int(show(v)[1:]) - 100 for j, v in mainp['words'].items() if j == e0['pl'] and show(v).startswith('w1')]
    vL = mainp['words'].get(e0['pL'], TOP)
    vI, vi = mainp['words'].get(e0['pI'], TOP), mainp['words'].get(e0['pi'], TOP)
    say(f'the start (startG 1194): MAIN calls f={show(mainp["f"])} at label {show(mainp["words"][0])} with {n} words, price {mainp["price"]}; '
        f'at label 0\'s index places w{e0["pI"]}, w{e0["pi"]}: {show(vI)}, {show(vi)} (con 0: as startG asks); at its length place '
        f'w{e0["pl"]}: {show(mainp["words"].get(e0["pl"], TOP))} (the main code\'s word {lj[0] if lj else "?"}: `.len` with lj = '
        f'{lj[0] if lj else "?"}); at its bound place w{e0["pL"]}: {show(vL)}')
    start_ok = vL[0] == 'lin' and vL[1] >= 100 and vL[2] == 0 and not vL[3]
    if start_ok:
        say(f'START: ACCEPTED with lL = {vL[1] - 100}, lj = {lj[0]}: bound {mainp["price"]} + {A[0]} + {e0["rx"]} g + {e0["rd"]} d')
    else:
        say(f'START: REFUSED for every claim table and every lL. startG asks `avG ws e.pL = .gl`, and mainG gives `.gl` only to one of the '
            f'main code\'s own words (MAIN passes {", ".join(f"w{x}" for x in own)}, at places '
            f'{sorted(j for j, v in mainp["words"].items() if v[0] == "lin" and v[1] >= 100)}); '
            f'MAIN passes the constant {show(vL)} at w{e0["pL"]} (printed at en = src = space = 0: the bound is the PROGRAM\'S constant en, '
            f'`.const (.int en)` in dnState, TypedDn.lean), which evalAG reads as `.con`. strlcpy\'s startL took its x as a constant; '
            f'startG has no such arm.')
    say('')
    # -- NOT THE CHECKER: the price of the obvious fix, for the seat's decision
    say('NOT THE CHECKER (a pricing of one fix, for the seat\'s decision; StepsCheckG has no such arm): gOk with the callee\'s g = g - c '
        'truncated at 0 (true of toNat (x - c) for c >= 0), c <= the low end not asked, fitsG at the corners as written:')
    hyp = dict(RULES, gtrunc=True)
    Wh = walks(labels, T, n, hyp)
    A1, i1 = least_a(labels, T, n, hyp, iters=300, W=Wh)
    say(f'  at rx = {rx} (half the worst trip): {"no fixpoint in 300 rounds (a claim linear in g cannot pay the trip that ends at g = 1 with half a trip)" if A1 is None else f"a fixpoint, a0 = {A1[0]}"}')
    lo, hi = rx, 4 * rx_full
    def conv(r):
        T2 = {k: dict(T[k], rx=r if T[k]['rx'] else 0) for k in T}
        A2, _ = least_a(labels, T2, n, hyp, iters=300, W=Wh)   # a walk reads no rate
        return A2, T2
    while lo < hi:
        mid = (lo + hi) // 2
        if conv(mid)[0] is None:
            lo = mid + 1
        else:
            hi = mid
    A2, T2 = conv(lo)
    if A2 is not None:
        bad2 = sorted(k for k in T2 for p in labels[k] if accepts(k, p, T2, A2, n, hyp) is not None)
        say(f'  the least rx with a fixpoint: {lo} (the worst trip net of rd is {rx_full}); then a0 = {A2[0]}, labels refused '
            f'{sorted(set(bad2))}; with a start that read the constant bound, the word program would cost at most '
            f'{mainp["price"]} + {A2[0]} + {lo} en + {rd} Ld = {mainp["price"] + A2[0]} + {lo} en + {rd} Ld (machine +3).')
    say('')
    say('assumptions in the reading of the printer (each could make Lean disagree with this model; none touches the two findings):')
    say('  `wI+c*` taken as ONE checked AOp add/sub of c (a chain with a 64-bit mop step in it reads top in AVG, and the printer keeps *);')
    say('  `wI` taken as the word unchanged (a 64-bit mop add of 0 would print the same and read top);')
    say('  `w7*` at label 7 taken as `w7 + 0` with the word on the LEFT (arithG has no `con + gl` arm).')
    say(f'verdict: {"EVERY LABEL PASSES" if not fails else f"{len(fails)} LABEL(S) FAIL: {sorted(fails)}"}; start {"accepted" if start_ok else "REFUSED"}')
    if outp:
        with open(outp, 'x', encoding='utf-8') as fh:
            fh.write('\n'.join(OUT) + '\n')
    return 0 if not fails else 1

if __name__ == '__main__':
    sys.exit(main())
