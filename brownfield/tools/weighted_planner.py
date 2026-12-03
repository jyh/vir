#!/usr/bin/env python3
"""weighted_planner.py — STATUS-vir row 612: a WEIGHTED stage-3 planner, scored against PREDICTIONS-WEIGHTED-PLANNER.

usage: python3 -I tools/weighted_planner.py [--tree BLOCK ...]    (any cwd; BLOCK as prog:tag, e.g. m2:9)

No Lean is run. The weights come from ONE log, logs/bf-346.log (row 611's step profile), through tools/step_cost_table.py's join;
nothing is typed. The rules are the pin's:
- PRIMS: an ite's condition; a letOp's operands, all of them (the stepper's inRL checks the list); a letE's bound atom.
- W(kind, p): a measured class → the mean of its increments; an unmeasured p ≥ 1 for ite/load/store → W(kind, 2) × 2^(p − 2);
  letE or `.m` at p ≥ 1 → W(load, p); any other memory op → W(store, p).
- An ite whose condition has no prim, or is `not[…]` with no other prim, is SPLIT (srcR_iteB): weight W(load, 0), both arms
  summed. Every other ite is DECIDED from context: W(ite, p), its costlier arm only.
- A JUMP leaf costs dfull − d12 (y8R's close), a `ret` leaf efull − e10 (y9R's); the entry costs mean(e0, d0).
- COST(block) = entry + the tree; θ = 200000; FLAGGED iff COST ≥ θ.
The sets are tools/cut_planner.py's (parsed from PREDICTIONS-CUT-PLANNER); m2 b8 and b9 fitted the weights and are not scored.
For each program it prints the stepper macros its stage-3 Src file uses: the weights are vstepRSN's (SrcRN), and a program proved
with another stepper is scored anyway, with that limit printed beside it.
What it does not see: the kernel, a split's real cost, a guard decided TRUE, and anything a proof does besides walking.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LOG = os.path.join(ROOT, 'logs', 'bf-346.log')
THETA = 200000
FIT = {('m2', 8), ('m2', 9)}
# the stage-3 Src file of each program (S2B naming); the tool checks each names its program's TL definition
SRC = {'crc32': 'SrcCv', 'strlcpy': 'SrcSv', 'D6': 'SrcUv', 'adler': 'SrcAv', 'sum_copy': 'SrcSf', 'm2': 'SrcMv'}


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


CP = load('cut_planner')
SCT = load('step_cost_table')
prims = SCT.prims


def node_prims(c):
    if c[0] == 'ite':
        return prims(c[1])
    if c[0] == 'letOp':
        return sum(prims(a) for a in c[2])
    if c[0] == 'letE':
        return prims(c[1][1])
    raise CP.Refuse('node_prims: %s' % c[0])


def kind_of(c):
    if c[0] == 'letE':
        return 'letE'
    if c[0] == 'letOp':
        if isinstance(c[1], str):
            return c[1] if c[1] in ('load', 'store') else 'memop'
        return 'm'
    return 'ite'


def is_split(cond):
    p = prims(cond)
    return p == 0 or (p == 1 and cond[0] == 'prim' and cond[1] == 'not')


class Model:
    def __init__(self):
        hb, series = SCT.join(LOG, CP)
        cls = {}
        for _, _, steps in series:
            for k, c, kind, pc, delta, text in steps:
                if node_prims(c) != pc:   # the pin counts ALL operands; the join counted the offset: equal on the fitted arms, or refuse
                    raise CP.Refuse('prims differ at %s: all operands %d, offset %d' % (text, node_prims(c), pc))
                cls.setdefault((kind, pc), []).append(delta)
        self.measured = {k: sum(v) / float(len(v)) for k, v in cls.items()}
        self.n = {k: len(v) for k, v in cls.items()}
        self.entry = (hb['e0'] + hb['d0']) / 2.0
        self.leaf_jump = hb['dfull'] - hb['d12']
        self.leaf_ret = hb['efull'] - hb['e10']
        self.hb = hb
        self.used = {}

    def W(self, kind, p):
        if (kind, p) in self.measured:
            w, how = self.measured[(kind, p)], 'measured n=%d' % self.n[(kind, p)]
        elif kind in ('ite', 'load', 'store') and p >= 1 and (kind, 2) in self.measured:
            w, how = self.measured[(kind, 2)] * 2.0 ** (p - 2), 'W(%s,2)·2^(%d)' % (kind, p - 2)
        elif kind in ('letE', 'm') and p >= 1:
            w, how = self.W('load', p), 'W(load,%d)' % p
        elif kind == 'memop':
            w, how = self.W('store', p), 'W(store,%d)' % p
        else:
            raise CP.Refuse('no weight rule for (%s, %d)' % (kind, p))
        self.used.setdefault((kind, p), (w, how))
        return w

    def tree(self, c):
        t = c[0]
        if t == 'ret':
            return self.leaf_ret
        if t == 'app':
            return self.leaf_jump
        if t == 'ite':
            if is_split(c[1]):
                self.used.setdefault(('split-ite', prims(c[1])), (self.W('load', 0), 'W(load,0), assumed'))
                return self.W('load', 0) + self.tree(c[2]) + self.tree(c[3])
            return self.W('ite', prims(c[1])) + max(self.tree(c[2]), self.tree(c[3]))
        if t == 'letE':
            return self.W('letE', node_prims(c)) + self.tree(c[3])
        if t == 'letOp':
            return self.W(kind_of(c), node_prims(c)) + self.tree(c[4])
        raise CP.Refuse('tree: unknown node %s' % t)

    def cost(self, body):
        return self.entry + self.tree(body)


def main(argv):
    M = Model()
    pos, cal_prog, rep, pin_sha = CP.pin_sets()
    print('WEIGHTS from logs/bf-346.log (entry %.0f, JUMP leaf %d, ret leaf %d, θ %d); PREDICTIONS-CUT-PLANNER sha256/12=%s'
          % (M.entry, M.leaf_jump, M.leaf_ret, THETA, pin_sha))
    for (k, p), w in sorted(M.measured.items()):
        print('  measured  %-5s prims %d  W %9.1f  (n %d)' % (k, p, w, M.n[(k, p)]))

    rows, srcinfo = [], {}
    for name, ll, flags, tl in CP.PROGRAMS:
        prog, info, same = CP.build(name, ll, flags, tl)[:3]
        if not same:
            raise CP.Refuse('%s: T does not regenerate %s (the subject control)' % (name, tl))
        srcf = os.path.join(ROOT, 'Brownfield', 'S2B', SRC[name] + '.lean')
        stxt = open(srcf, encoding='utf-8').read()
        tlname = re.search(r'^def (\w+)_body : Code :=$', open(os.path.join(ROOT, tl), encoding='utf-8').read(), re.M).group(1)
        if tlname not in stxt:
            raise CP.Refuse('%s: %s does not name %s' % (name, SRC[name], tlname))
        mac = {}
        for m in re.findall(r'\b(vrun[A-Za-z]*|vstep[A-Za-z]*)\b', stxt):
            mac[m] = mac.get(m, 0) + 1
        srcinfo[name] = (SRC[name], mac)
        for tag, lab, body in CP.blocks_of(prog, info):
            if (name, tag) in FIT:
                role = 'FIT'
            elif (name, tag) in pos:
                role = 'POS'
            elif (name, tag) == rep:
                role = 'REP'
            else:
                role = 'NEG'
            rows.append((name, tag, lab, role, M.cost(body), body))

    print('\n  rules used beyond the measured classes:')
    for (k, p), (w, how) in sorted(M.used.items()):
        if (k, p) not in M.measured:
            print('  derived   %-9s prims %d  W %9.1f  (%s)' % (k, p, w, how))
    print('\n== STEPPERS (the weights are vstepRSN\'s, SrcRN)')
    for name, (f, mac) in srcinfo.items():
        print('  %-8s %-6s %s%s' % (name, f, ', '.join('%s %d' % kv for kv in sorted(mac.items())),
                                  '' if 'vrunRSN' in mac else '   ← another stepper: a limit, not re-weighted'))

    print('\n== BLOCKS: COST = entry + tree; FLAGGED iff COST ≥ θ = %d' % THETA)
    for name, tag, lab, role, cost, _ in rows:
        print('  %-8s b%-2d %-22s %s  COST %9.0f  %s' % (name, tag, lab, role, cost, 'FLAGGED' if cost >= THETA else ''))
    for a in argv[1:]:
        if a.startswith('--'):
            continue
        pr, tg = a.split(':')
        r = [x for x in rows if x[0] == pr and x[1] == int(tg)][0]
        print('\n== TREE %s b%d' % (pr, int(tg)))
        for ln in CP.fmt_arm(*max(CP.arms(r[5]), key=lambda a: len(a[0]))):
            print(ln)

    get = {(r[0], r[1]): r for r in rows}
    b9, b8 = get[('m2', 9)][4], get[('m2', 8)][4]
    ef, df = M.hb['efull'], M.hb['dfull']
    w1 = abs(b9 - ef) <= 0.05 * ef and b9 >= THETA and abs(b8 - df) <= 0.05 * df and b8 < THETA
    P = [r for r in rows if r[3] == 'POS']
    N = [r for r in rows if r[3] == 'NEG']
    pf = [r for r in P if r[4] >= THETA]
    nf = [r for r in N if r[4] >= THETA]
    hn = max(N, key=lambda r: r[4])
    d6 = get[('D6', 12)][4]
    sc = get[rep][4]
    print('\n== SCORE (PREDICTIONS-WEIGHTED-PLANNER; a flagged NEGATIVE is owed a read of its Src file before WP3 is final)')
    print('  WP1 %s  COST(m2 b9) %.0f vs efull %d (%+.1f%%); COST(m2 b8) %.0f vs dfull %d (%+.1f%%)' % (
        'HOLDS' if w1 else 'FALSE', b9, ef, 100.0 * (b9 - ef) / ef, b8, df, 100.0 * (b8 - df) / df))
    print('  WP2 %s  positives flagged %d/%d: %s' % ('HOLDS' if len(pf) == len(P) else 'FALSE', len(pf), len(P),
                                                   ', '.join('%s b%d %.0f' % (r[0], r[1], r[4]) for r in P)))
    print('  WP3 %s  negatives flagged %d of %d%s' % ('HOLDS' if not nf else 'FALSE AT THE TOOL', len(nf), len(N),
                                                    (': ' + ', '.join('%s b%d %.0f' % (r[0], r[1], r[4]) for r in nf)) if nf else ''))
    print('  WP4 %s  highest negative %s b%d %.0f; D6 b12 %.0f vs COST(m2 b8) %.0f (%+.1f%%)' % (
        'HOLDS' if (hn[0], hn[1]) == ('D6', 12) and abs(d6 - b8) <= 0.05 * b8 else 'FALSE', hn[0], hn[1], hn[4], d6, b8,
        100.0 * (d6 - b8) / b8))
    print('  WP5 %s  REPORTED %s b%d COST %.0f' % ('HOLDS' if sc < THETA else 'FALSE', rep[0], rep[1], sc))
    lo = min(P, key=lambda r: r[4])
    print('  margin: lowest positive %s b%d %.0f; highest negative %s b%d %.0f' % (lo[0], lo[1], lo[4], hn[0], hn[1], hn[4]))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except (CP.Refuse, SCT.Refuse) as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
