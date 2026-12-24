#!/usr/bin/env python3
"""cjson_inductive.py: row 1058 (READ-1058): is `0 <= into <= json <= L` kept by EVERY block of T's term, from every state that has it, when the cells are forgotten? No Lean is run.

usage: python3 -I -B tools/cjson_inductive.py [--selftest]     (any cwd)

tools/cjson_cellfree.py walks the LLVM text from the entry: it says that the REACHED states have the statement. An induction on the number of steps (`srcR_family`, attempts/Read1055Probe.lean) needs more: that the statement is kept from every
state that has it, reached or not. This tool asks that of T's own term (cut_planner.PRICED `cjson_j`, the term of CJV.FatC), with T's node shapes and an evaluator written here: a loaded value is ANY, an operator on ANY gives ANY, a test on ANY goes
both ways, and a load or a store outside of the region ends that path. Each of the 49 blocks is run from every (into, json) with 0 <= into <= json <= L, the four flags ANY, to its next jump, for L = 1 to 8.
Printed: the paths, the jumps that break the statement, the least and the largest number that any `prim` computes (as a distance from L), and the `prim`s that do arithmetic on ANY (such a number would have no bound at all).
--selftest: P1 the statement `into < json` is broken; P2 with loads outside of the region let through, json passes L; P3 a planted `prim add` on a loaded value is counted.
LIMITS: lengths 1 to 8, and a walk is no proof. The layer operators are not looked into: their results are ANY, and `Tm.HeadInR` asks nothing of them.
"""
import importlib.util
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ANY = ('any',)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    old, sys.argv = sys.argv, [name]
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def term():
    T, CP = load('T', f'{HERE}/llvm2s1.py'), load('cut_planner', f'{HERE}/cut_planner.py')
    (_, ll, flags, _), = [p for p in CP.PRICED if p[0] == 'cjson_j']
    prog, info, _ = T.translate(open(f'{os.path.dirname(HERE)}/{ll}', encoding='utf-8').read(), **flags)
    assert info['layout'] and info['slots'], info
    return prog


class Walk:
    def __init__(self, L, leak=False):
        self.L, self.leak = L, leak
        self.lo = self.hi = 0
        self.anyarith = 0
        self.ends = 0

    def ev(self, o, rho):
        t = o[0]
        if t == 'var':
            for nm, v in rho:
                if nm == o[1]:
                    return v
            if isinstance(o[1], str) and o[1].startswith(('ARG_', 'CAP_')):
                return ('cap', 0)
            raise SystemExit('REFUSED: a variable with no value: %r' % (o,))
        if t in ('int', 'bool'):
            return (t, o[1])
        if t == 'bits':
            return ANY
        if t == 'cap':
            return ('cap', 0)
        if t == 'code':
            return ('code', o[1], o[2], o[3])
        if t == 'pair':
            return ('pair', self.ev(o[1], rho), self.ev(o[2], rho))
        if t in ('fst', 'snd'):
            v = self.ev(o[1], rho)
            if v[0] != 'pair':
                raise SystemExit('REFUSED: %s of %r' % (t, v[0]))
            return v[1] if t == 'fst' else v[2]
        if t == 'prim':
            vs = [self.ev(a, rho) for a in o[2]]
            if o[1] in ('add', 'sub', 'mul', 'max'):
                if ANY in vs:
                    self.anyarith += 1
                    return ANY
                a, b = vs[0][1], vs[1][1]
                r = {'add': a + b, 'sub': a - b, 'mul': a * b, 'max': max(a, b)}[o[1]]
                self.lo, self.hi = min(self.lo, r), max(self.hi, r - self.L)
                return ('int', r)
            if ANY in vs:
                return ANY
            a = vs[0][1]
            b = vs[1][1] if len(vs) > 1 else None
            return ('bool', {'lt': lambda: a < b, 'le': lambda: a <= b, 'eq': lambda: a == b, 'and': lambda: a and b, 'or': lambda: a or b, 'not': lambda: not a}[o[1]]())
        raise SystemExit('REFUSED: an atom that this walk does not know: %s' % t)

    def run(self, c, rho, k=()):
        """every jump (block, into, json) that this code can end in; None for a return"""
        out, todo = [], [(c, rho, k)]
        while todo:
            c, rho, k = todo.pop()
            t = c[0]
            if t == 'ret':
                v = self.ev(c[1], rho)
                if k:
                    (c2, rho2, nm), rest = k[0], k[1:]
                    todo.append((c2, [(nm, v)] + rho2, rest))
                else:
                    out.append(None)
            elif t == 'letE':
                todo.append((c[1], rho, ((c[3], rho, c[2]),) + k))
            elif t == 'letOp':
                vs, op = [self.ev(a, rho) for a in c[2]], c[1]
                if isinstance(op, tuple):
                    r = ANY
                elif op in ('load', 'store'):
                    if vs[0][0] != 'cap' or vs[1][0] != 'int':
                        raise SystemExit('REFUSED: %s at %r' % (op, vs[:2]))
                    if not 0 <= vs[1][1] < self.L and not (self.leak and vs[1][1] >= 0):
                        self.ends += 1
                        continue
                    r = ANY if op == 'load' else vs[0]
                else:
                    raise SystemExit('REFUSED: the operator %s' % op)
                todo.append((c[4], [(c[3], r)] + rho, k))
            elif t == 'ite':
                v = self.ev(c[1], rho)
                if v == ANY or v[1]:
                    todo.append((c[2], rho, k))
                if v == ANY or not v[1]:
                    todo.append((c[3], rho, k))
            elif t == 'app':
                x = self.ev(c[2], rho)
                if self.ev(c[1], rho)[0] != 'code' or x[1][0] != 'int' or k:
                    raise SystemExit('REFUSED: a jump that is not to a block')
                w, j = x[2][1], x[2][2][1]
                if w[0] != 'int' or j[0] != 'int':
                    raise SystemExit('REFUSED: an index that comes from a cell: %r' % (x[1],))
                out.append((x[1][1], w[1], j[1]))
            else:
                raise SystemExit('REFUSED: a node that this walk does not know: %s' % t)
        return out


def body_of(prog):
    if prog[0] != 'app' or prog[1][0] != 'code':
        raise SystemExit('REFUSED: the term is not one application of a dispatcher')
    _, rec, names, body = prog[1]
    return body, names, ('code', rec, names, body)


def tests(c):
    """the tags of the dispatcher's chain: `ite (fst x == k) block rest`"""
    out = []
    while c[0] == 'ite' and c[1][0] == 'prim' and c[1][1] == 'eq' and c[1][2][0][0] == 'fst' and c[1][2][1][0] == 'int':
        out.append(c[1][2][1][1])
        c = c[3]
    return out


def survey(prog, Ls, good=lambda w, j, L: 0 <= w <= j <= L, leak=False):
    body, names, self_ = body_of(prog)
    n = len(tests(body)) + 1           # the last block is the chain's default
    paths = ends = anyarith = 0
    lo, hi, bad, ret, seen = 0, 0, [], 0, set()
    for L in Ls:
        for b in range(n):
            for j in range(L + 1):
                for w in range(L + 1):
                    if not good(w, j, L):
                        continue
                    W = Walk(L, leak)
                    st = ('pair', ('int', b), ('pair', ('int', w), ('pair', ('int', j), ('pair', ('cap', 0), ('pair', ANY, ('pair', ANY, ('pair', ANY, ('pair', ANY, ('int', 0)))))))))
                    for r in W.run(body, [(names[0], st), (names[1], self_)]):
                        paths += 1
                        if r is None:
                            ret += 1
                            continue
                        seen.add((b, r[0]))
                        if not good(r[1], r[2], L):
                            bad.append((L, b, w, j) + r)
                    ends += W.ends
                    anyarith += W.anyarith
                    lo, hi = min(lo, W.lo), max(hi, W.hi)
    return dict(blocks=n, paths=paths, ends=ends, ret=ret, bad=bad, lo=lo, hi=hi, anyarith=anyarith, edges=len(seen))


def plant(c, done):
    """the first load whose value is named: an `add` of it and 1 is put into the test behind it"""
    if done[0] or not isinstance(c, tuple):
        return c
    if c and c[0] == 'letOp' and c[1] == 'load':
        done[0] = True
        return c[:4] + (('ite', ('prim', 'eq', [('prim', 'add', [('var', c[3]), ('int', 1)]), ('int', 0)]), c[4], c[4]),)
    return tuple(plant(x, done) for x in c)


def selftest(prog):
    p1 = bool(survey(prog, [3], good=lambda w, j, L: 0 <= w <= L and 0 <= j <= L and (w < j or j == 0 == w))['bad'])
    p2 = any(b[6] > b[0] for b in survey(prog, [3], leak=True)['bad'])
    r = survey(plant(prog, [False]), [3])
    p3 = r['anyarith'] > 0 and survey(prog, [3])['anyarith'] == 0
    print('selftest: P1 %s P2 %s P3 %s' % (p1, p2, p3))
    return 0 if p1 and p2 and p3 else 1


def main(argv):
    if argv[1:] not in ([], ['--selftest']):
        print('REFUSED: no argument but --selftest')
        return 5
    prog = term()
    if argv[1:]:
        return selftest(prog)
    r = survey(prog, range(1, 9))
    print('%(blocks)d blocks, %(edges)d edges, %(paths)d paths to a jump or a return (%(ret)d returns), %(ends)d ended at a load or a store outside of the region' % r)
    print('jumps that break 0 <= into <= json <= L: %d %s' % (len(r['bad']), r['bad'][:6]))
    print('numbers that a prim computes: from %d to L%+d; prims that do arithmetic on a cell: %d' % (r['lo'], r['hi'], r['anyarith']))
    return 0 if not r['bad'] and not r['anyarith'] else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
