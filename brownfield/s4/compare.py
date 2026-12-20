#!/usr/bin/env python3
"""Compare the decoded image with the proved Program, instruction by instruction (PREDICTIONS-S4-DEFLATE.md, SF3).
usage: compare.py LISTING KIND DECODED
It reads Lean's `repr` (LISTING's last column) and XED's fields (decode.c). It never reads the assembler text. Both sides become
(address, length, operation, operands); a form it does not know is a difference, never skipped. rc 0 iff all agree, N of N."""
import re, sys

XCC = dict(zip('o no b ae e ne be a s ns p np l ge le g'.split(), 'O NO B NB Z NZ BE NBE S NS P NP L NL LE NLE'.split()))
NAME = {'mov': 'MOV', 'lea': 'LEA', 'push': 'PUSH', 'pop': 'POP', 'ret': 'RET_NEAR', 'jmp': 'JMP', 'call': 'CALL_NEAR', 'imulr': 'IMUL'}
TOKEN = re.compile(r'\s*(:=|[(){},]|-?0x[0-9a-f]+#64|0x[0-9a-f]+#8|[A-Za-z_][\w.]*|-?\d+)')


def parse(s):
    """A Lean `repr` as nested lists: (f a b) is ['f', a, b], a structure is a dict, an atom is its last name part."""
    toks, pos = [], 0
    while s[pos:].strip():
        m = TOKEN.match(s, pos)
        assert m, ('token', s[pos:pos + 40])
        toks.append(m.group(1))
        pos = m.end()
    i = 0

    def atom():
        nonlocal i
        t = toks[i]
        i += 1
        if t == '(':
            x = app()
            assert toks[i] == ')'
            i += 1
            return x
        if t == '{':
            d = {}
            while toks[i] != '}':
                k = toks[i]
                assert toks[i + 1] == ':='
                i += 2
                d[k] = app()
                if toks[i] == ',':
                    i += 1
            i += 1
            return d
        if t.endswith('#64'):
            v = int(t[:-3], 16)
            return v - (1 << 64) if v >> 63 else v
        if t.endswith('#8'):
            return int(t[:-2], 16)
        return t.split('.')[-1]

    def app():
        xs = [atom()]
        while i < len(toks) and toks[i] not in (')', '}', ','):
            xs.append(atom())
        return xs[0] if len(xs) == 1 else xs
    r = app()
    assert i == len(toks), 'trailing tokens'
    return r


def reg(x):
    if isinstance(x, list):  # `some r`
        assert x[0] == 'some'
        x = x[1]
    return 'INVALID' if x == 'none' else x.upper()


def mem(e, width):
    assert e.get('ripRel') == 'false' and e.get('seg') == 'none' and e.get('lock', 'false') == 'false', ('memory form', e)
    sc = int(e['scale'][1:])
    idx = reg(e['index'])
    return f'm:{width}:{reg(e["base"])}:{idx}:{sc if idx != "INVALID" else 0}:{e["disp"]}'


def operand(o):
    if o[0] == 'reg':
        assert o[2] == 'false', 'high byte register'
        return 'r:' + reg(o[1])
    return mem(o[1], 8) if o[0] == 'mem' else f'i:{o[1]}'


def want(r):
    """(operation, operands) of a Lean Op, in XED's names."""
    o = parse(r)
    if o == 'ret':
        return 'RET_NEAR', []
    h = o[0]
    if h in ('jmp', 'call'):
        assert o[1][0] == 'rel'
        return NAME[h], [f'd:{o[1][1]}']
    if h == 'jcc':
        return 'J' + XCC[o[1]], [f'd:{o[2]}']
    if h == 'setcc':
        return 'SET' + XCC[o[1]], [operand(o[2]) + '/8']
    if h == 'bin':
        assert o[2] == 'q'
        return o[1].upper(), [operand(o[3]), operand(o[4])]
    if h == 'shift':                                               # the one form that master's s4/compare.py does not have
        assert o[2] == 'q' and (o[4] == 'cl' or o[4][0] == 'imm8')
        return o[1].upper(), [operand(o[3]), 'r:RCX/8' if o[4] == 'cl' else f'i:{o[4][1]}']
    if h == 'movx':                                                # row 1000's wrapper: its byte load (movzx), and WX2's movsx
        assert o[2] == 'q' and o[3] == 'b' and o[5][0] == 'mem', ('movx form', o)
        return {'zero': 'MOVZX', 'sign': 'MOVSX'}[o[1]], ['r:' + reg(o[4]), mem(o[5][1], 1)]
    assert o[1] == 'q', ('size', o)
    if h == 'lea':
        return 'LEA', ['r:' + reg(o[2]), mem(o[3], 0)]
    if h == 'imulr':
        assert o[4] == 'none'
        return 'IMUL', ['r:' + reg(o[2]), operand(o[3])]
    return NAME[h], [operand(x) for x in o[2:]]


def main(listing, kind, decoded):
    L = [l.rstrip('\n').split('\t') for l in open(listing, encoding='utf-8')]
    end = L.pop()
    assert end[0] == 'END' and int(end[1]) == len(L)
    W = [l for l in L if l[0] == kind]
    D = [l.rstrip('\n').split('\t') for l in open(decoded)]
    bad, cache, ops = [], {}, {}
    for i in range(max(len(W), len(D))):
        w = d = None
        if i < len(W):
            _, a, n, _, r = W[i]
            if r not in cache:
                cache[r] = want(r)
            w = (int(a), int(n), cache[r][0], cache[r][1])
        if i < len(D):
            d = (int(D[i][0]), int(D[i][1]) if D[i][1].isdigit() else D[i][1], D[i][2], [re.sub(r'^(m:\d+:\w+:INVALID):\d+:', r'\1:0:', x) for x in D[i][3:]])
        if w == d:
            ops[w[2]] = ops.get(w[2], 0) + 1
        else:
            bad.append((i, w, d))
    last = D[-1]
    endok = last[1].isdigit() and int(last[0]) + int(last[1]) == int(W[-1][1]) + int(W[-1][2])
    if kind == 'P':
        endok = endok and int(last[0]) + int(last[1]) - int(W[0][1]) == int(end[2])  # `bytes` of the whole code
    print(f'COMPARE {kind}: agree {len(W) - sum(1 for b in bad if b[1])} of {len(W)}, decoded {len(D)}, differ {len(bad)}, ends together {endok}')
    for b in bad[:3]:
        print('  first differences:', b)
    print('  operations', dict(sorted(ops.items(), key=lambda x: -x[1])))
    return 0 if not bad and endok and len(W) == len(D) else 1


sys.exit(main(*sys.argv[1:4]))
