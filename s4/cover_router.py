#!/usr/bin/env python3
"""cover_router.py LISTING.tsv WORLDS.tsv EXPECTED.tsv [WORLDS.tsv EXPECTED.tsv]...: which way does each conditional jump of the compiled
router go? (PREDICTIONS-S4-ROUTER-COVER.md)
Runs the listing (the `P` lines that Emit.lean prints) in a small x86-64 interpreter of its own, from run_router.c's start state, on each
world. The status and the cells of every world must be those of EXPECTED.tsv: that is what vouches for the interpreter. Then the five
worlds of score_router.py's room run, at each of its rooms. Counts the jumps that went both ways at full room, the ones that did only
with less room, and prints the rest by kind, with the number of different operands that the compare before them met. No Lean, no
processor, no assembler: the operand texts are read, and every memory access must be to a whole word at a multiple of 8.
Exit 0 iff every world agrees and, with two populations, the jumps are divided as RC3 says."""
import re, sys

M64 = (1 << 64) - 1
BASE, ENVLO, ROOM = 0x200000000000, 0x200100000000, 0x10000
ENV0, STKLO, BUF, CB, REGION = ENVLO + ROOM - 16, 0x200110000000, 0x200120000000, 0x200130000000, 0x200200000000
RSP0, RET = STKLO + ROOM - 8, 0x200140001000
STATUS = ['DONE', 'FAULT', 'OVF', 'RES']
sg = lambda v: v - (1 << 64) if v >> 63 else v


class Machine:
    def __init__(self, lines):
        self.I, self.order = {}, []
        for _, a, n, text in lines:
            self.I[int(a)] = self.decode(int(a), int(n), text)
            self.order.append((int(a), int(n), text))
        self.edges = {a: set() for a, _, t in self.order if t.startswith('!jcc')}

    def ea(self, t):
        """[b + i*s - d] as a function of the registers"""
        regs, k = [], 0
        for sign, x in re.findall(r'([+-]?) *([^ +-]+)', t):
            if re.fullmatch(r'\d+', x):
                k += -int(x) if sign == '-' else int(x)
            else:
                r, _, s = x.partition('*')
                assert sign != '-', t
                regs.append((r, int(s or 1)))
        return lambda R: (sum(R[r] * s for r, s in regs) + k) & M64

    def operand(self, t):
        """(read, write) of one operand text"""
        m = re.fullmatch(r'qword ptr \[(.*)\]', t)
        if m:
            f = self.ea(m.group(1))

            def rd(S):
                a = f(S.R)
                assert a % 8 == 0, hex(a)
                return S.M[a]                       # a word that run_router.c did not set is a KeyError

            def wr(S, v):
                a = f(S.R)
                assert a % 8 == 0 and (a in S.M or ENVLO <= a < ENVLO + ROOM or STKLO <= a < STKLO + ROOM or BUF <= a < BUF + 512), hex(a)
                S.M[a] = v
            return rd, wr
        if re.fullmatch(r'-?\d+', t):
            v = int(t) & M64
            return (lambda S: v), None
        assert re.fullmatch(r'r[a-z0-9]+', t), t
        return (lambda S: S.R[t]), (lambda S, v: S.R.__setitem__(t, v))

    def decode(self, a, n, text):
        nxt = a + n
        op, _, rest = text.partition(' ')
        if op == '!jcc':
            cc, d = rest.split()
            to = (nxt + int(d)) & M64
            test = {'b': lambda S: S.cf, 'ae': lambda S: not S.cf, 'o': lambda S: S.of, 's': lambda S: S.sf, 'ge': lambda S: S.sf == S.of,
                    'ne': lambda S: not S.zf}[cc]

            def go(S):
                t = bool(test(S))
                self.edges[a].add(t)
                return to if t else nxt
            return go
        if op in ('!jmp', '!call'):
            to = (nxt + int(rest)) & M64
            if op == '!jmp':
                return lambda S: to

            def call(S):
                S.push(nxt)
                return to
            return call
        if op == 'ret':
            return lambda S: S.pop()
        args = re.split(r', (?![^\[]*\])', rest)
        if op == 'lea':
            f, (_, w) = self.ea(re.fullmatch(r'\[(.*)\]', args[1]).group(1)), self.operand(args[0])
            return lambda S: (w(S, f(S.R)), nxt)[1]
        if op in ('sete', 'setl', 'setle'):
            assert args == ['dl'], text
            test = {'sete': lambda S: S.zf, 'setl': lambda S: S.sf != S.of, 'setle': lambda S: S.zf or S.sf != S.of}[op]

            def setcc(S):
                S.R['rdx'] = S.R['rdx'] & ~0xff | bool(test(S))
                return nxt
            return setcc
        ops = [self.operand(x) for x in args]
        (r0, w0), r1 = ops[0], ops[1][0] if len(ops) > 1 else None
        if op == 'mov':
            return lambda S: (w0(S, r1(S)), nxt)[1]
        if op == 'push':
            return lambda S: (S.push(r0(S)), nxt)[1]
        if op == 'pop':
            return lambda S: (w0(S, S.pop()), nxt)[1]
        assert op in ('add', 'sub', 'cmp', 'imul', 'and', 'test'), text

        def alu(S):
            x, y = r0(S), r1(S)
            full = {'add': sg(x) + sg(y), 'sub': sg(x) - sg(y), 'cmp': sg(x) - sg(y), 'imul': sg(x) * sg(y)}.get(op, sg(x & y))
            v = full & M64
            S.of = sg(v) != full
            S.cf = x + y > M64 if op == 'add' else x < y if op in ('sub', 'cmp') else S.of
            S.zf, S.sf = v == 0, v >> 63 == 1
            if op == 'imul':
                S.zf = S.sf = None              # undefined on the processor: a later read of it would fail below
            if op not in ('cmp', 'test'):
                w0(S, v)
            return nxt
        return alu

    def run(self, cells, er=ROOM - 16, sr=ROOM - 8):
        S = State(cells, er, sr)
        pc = BASE
        for _ in range(200000):
            if pc == RET:
                return STATUS[S.M[CB]], [sg(S.M[REGION + 8 * i]) for i in range(len(cells))]
            pc = self.I[pc](S)
        raise AssertionError('no return')


class State:
    def __init__(self, cells, er, sr):
        self.R = {r: None for r in 'rax rcx rdx r13'.split()}
        self.R |= {'r14': BUF, 'rbx': CB, 'r12': ENV0, 'rsp': RSP0}
        self.M = {REGION + 8 * i: v & M64 for i, v in enumerate(cells)}
        self.M |= {CB + 16: ENV0 - er, CB + 24: RSP0 - sr, ENV0: REGION, ENV0 + 8: len(cells), RSP0: RET, CB: 0, CB + 8: 0}
        self.cf = self.of = self.zf = self.sf = None

    def push(self, v):
        self.R['rsp'] -= 8
        assert self.R['rsp'] >= STKLO
        self.M[self.R['rsp']] = v

    def pop(self):
        v = self.M[self.R['rsp']]
        self.R['rsp'] += 8
        return v


def load(path):
    return Machine([l.split('\t')[:4] for l in open(path, encoding='utf-8') if l.startswith('P\t')])


def read_worlds(path):
    for l in open(path):
        n, k, c = l.rstrip('\n').split('\t')
        yield n, k, [int(x) for x in c.split(' ')]


FIVE = ['w-trunc', 'w-magic', 'w-acl', 'w-rate', 'a-23-1-1']            # score_router.py's room run
ONE_WAY = {'literal index': 34, 'a boolean, not 1': 2, 'argued': 5, 'room, after the test at 126': 2}      # RC3
ARGUED = {378, 444, 453, 459, 461}


def watch(m, seen):
    """record the operands of the instruction before each conditional jump"""
    for i, (a, _, _) in enumerate(m.order):
        if a in m.edges:
            p, _, text = m.order[i - 1]
            rs = [m.operand(x)[0] for x in re.split(r', (?![^\[]*\])', text.partition(' ')[2])]

            def step(S, f=m.I[p], rs=rs, out=seen.setdefault(a, set())):
                out.add(tuple(rd(S) for rd in rs))
                return f(S)
            m.I[p] = step


def agree(m, worlds, expected):
    E = [l.rstrip('\n').split('\t') for l in open(expected, encoding='utf-8')][1:-1]
    bad, by = [], {}
    for e, (n, _, c) in zip(E, worlds, strict=True):
        status, cells = m.run(c)
        changed = ','.join(f'{i}:{v}' for i, (v, u) in enumerate(zip(cells, c)) if v != u) or '-'
        by[status] = by.get(status, 0) + 1
        if (e[0], e[2], e[6]) != (n, status, changed):
            bad.append((n, e[2], status, e[6], changed))
    print(f'COVER-ORACLE {len(E) - len(bad)} of {len(E)} worlds as in {expected.split("/")[-1]}:', dict(sorted(by.items())), *bad[:3])
    return not bad


def main():
    m, seen, a = load(sys.argv[1]), {}, sys.argv[2:]
    watch(m, seen)
    pops = [(list(read_worlds(w)), e) for w, e in zip(a[::2], a[1::2], strict=True)]
    ok = all([agree(m, w, e) for w, e in pops])
    both = lambda: {x for x, s in m.edges.items() if len(s) == 2}
    full = both()
    cells = {n: c for w, _ in pops for n, _, c in w}
    for n in FIVE:
        for er in range(0, 289, 8):
            m.run(cells[n], er=er)
        for sr in range(16, 65, 8):
            m.run(cells[n], sr=sr)
    room = both() - full
    print(f'COVER jumps {len(m.edges)}: both ways at full room {len(full)}, only with less room {len(room)}, one way {len(m.edges) - len(full | room)}')
    kinds = {}
    for i, (x, _, text) in enumerate(m.order):
        if x in m.edges and x not in full | room:
            cc = text.split()[1]
            kind = ('argued' if i in ARGUED else 'room, after the test at 126' if cc == 'b' else 'OPEN' if len(seen[x]) != 1
                    else 'a boolean, not 1' if cc == 'ne' else 'literal index')
            kinds.setdefault(kind, []).append((i, cc, len(seen[x])))
    for k, v in sorted(kinds.items()):
        print(f'   {k}: {len(v)}:', ' '.join(f'{i}/{cc}/{n}' for i, cc, n in v))
    if len(pops) == 2:
        good = (len(full), len(room)) == (30, 24) and {k: len(v) for k, v in kinds.items()} == ONE_WAY
        print('RC3', 'as predicted' if good else 'NOT PREDICTED')
        ok = ok and good
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
