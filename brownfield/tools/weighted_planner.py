#!/usr/bin/env python3
"""weighted_planner.py — STATUS-vir row 612: a WEIGHTED stage-3 planner, scored against PREDICTIONS-WEIGHTED-PLANNER.

usage: python3 -I tools/weighted_planner.py [--tree BLOCK ...]    (any cwd; BLOCK as prog:tag, e.g. m2:9)
       python3 -I tools/weighted_planner.py --price NAME            (row 787 step 4: a program REGISTERED in cut_planner.EXTRA,
                                                                     priced under two readings, never scored; a pinned name refused)
       python3 -I tools/weighted_planner.py --selftest              (W1-W7; each goes red on its mutant)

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

    def tree(self, c, walk=False):
        t = c[0]
        if t == 'ret':
            return self.leaf_ret
        if t == 'app':
            return self.leaf_jump
        if t == 'ite':
            if is_split(c[1]):
                self.used.setdefault(('split-ite', prims(c[1])), (self.W('load', 0), 'W(load,0), assumed'))
                return self.W('load', 0) + self.tree(c[2], walk) + self.tree(c[3], walk)
            return self.W('ite', prims(c[1])) + max(self.tree(c[2], walk), self.tree(c[3], walk))
        if t == 'letE':
            if walk and c[1][0] != 'ret':
                return self.W('letE', 0) + self.bound(c[1]) + self.tree(c[3], walk)
            return self.W('letE', node_prims(c)) + self.tree(c[3], walk)
        if t == 'letOp':
            return self.W(kind_of(c), node_prims(c)) + self.tree(c[4], walk)
        raise CP.Refuse('tree: unknown node %s' % t)

    def bound(self, c):
        """The WALKED reading of a joined letE's bound code (row 787 step 4; an UNMEASURED rule, printed as a limit): the pinned
        ite/load/store/letE rules applied inside it; its ret leaves cost 0, since they return into the letE and close no block."""
        t = c[0]
        if t == 'ret':
            return 0.0
        if t == 'ite':
            if is_split(c[1]):
                return self.W('load', 0) + self.bound(c[2]) + self.bound(c[3])
            return self.W('ite', prims(c[1])) + max(self.bound(c[2]), self.bound(c[3]))
        if t == 'letE':
            if c[1][0] != 'ret':
                return self.W('letE', 0) + self.bound(c[1]) + self.bound(c[3])
            return self.W('letE', node_prims(c)) + self.bound(c[3])
        if t == 'letOp':
            return self.W(kind_of(c), node_prims(c)) + self.bound(c[4])
        raise CP.Refuse('bound: a %s inside a letE\'s bound code' % t)

    def cost(self, body, walk=False):
        return self.entry + self.tree(body, walk)


def joined_count(c):
    """letE nodes whose bound code is not a `ret` (row 558's joined form), the bound codes themselves included."""
    t = c[0]
    if t in ('ret', 'app'):
        return 0
    if t == 'ite':
        return joined_count(c[2]) + joined_count(c[3])
    if t == 'letE':
        return (1 + joined_count(c[1]) if c[1][0] != 'ret' else 0) + joined_count(c[3])
    if t == 'letOp':
        return joined_count(c[4])
    raise CP.Refuse('joined_count: unknown node %s' % t)


def high_prim_steps(c, p=4):
    """Steps at ≥ p prims, every arm and every bound code: the weights there are extrapolated by doubling."""
    t = c[0]
    if t in ('ret', 'app'):
        return 0
    if t == 'ite':
        return (prims(c[1]) >= p) + high_prim_steps(c[2], p) + high_prim_steps(c[3], p)
    if t == 'letE':
        own = (node_prims(c) >= p) if c[1][0] == 'ret' else high_prim_steps(c[1], p)
        return own + high_prim_steps(c[3], p)
    if t == 'letOp':
        return (node_prims(c) >= p) + high_prim_steps(c[4], p)
    raise CP.Refuse('high_prim_steps: unknown node %s' % t)


def price_rows(name, entry=None):
    """A program REGISTERED in cut_planner.EXTRA, priced under both readings; never a pinned program, never scored."""
    if any(p[0] == name for p in CP.PROGRAMS):
        raise CP.Refuse('%s is a PINNED program: the default run scores it; --price reads only cut_planner.EXTRA' % name)
    if entry is None:
        # row 916: cut_planner.PRICED (pricing only, never a record mode) is read beside EXTRA
        regs = list(CP.EXTRA) + list(getattr(CP, 'PRICED', []))
        reg = [p for p in regs if p[0] == name]
        if not reg:
            raise CP.Refuse('%s is not registered in cut_planner.EXTRA or PRICED (registered: %s)' % (
                name, ', '.join(p[0] for p in regs)))
        entry = reg[0]
    nm, ll, flags, tl = entry
    prog, info, same, n, sha, lname = CP.build(nm, ll, flags, tl)
    if not same:
        raise CP.Refuse('%s: T does not regenerate %s byte for byte (the subject control, CP1)' % (nm, tl))
    M = Model()
    rows = [(tag, lab, M.cost(body), M.cost(body, walk=True), joined_count(body), high_prim_steps(body), body)
            for tag, lab, body in CP.blocks_of(prog, info)]
    return rows, (M, n, sha, lname, flags, ll, tl)


def price(name):
    rows, (M, n, sha, lname, flags, ll, tl) = price_rows(name)
    where = 'PRICED' if any(p[0] == name for p in getattr(CP, 'PRICED', [])) else 'EXTRA'
    print('PRICE %s: REGISTERED in cut_planner.%s, NOT SCORED (in none of PREDICTIONS-CUT-PLANNER\'s sets)' % (name, where))
    print('  T: %s %s --name %s' % (ll, ' '.join(CP.flag_argv(flags)), lname))
    print('  CP1 subject control: T --lean IDENTICAL to %s (%d B sha256/12=%s)' % (tl, n, sha))
    print('WEIGHTS from logs/bf-346.log (entry %.0f, JUMP leaf %d, ret leaf %d, θ %d)' % (M.entry, M.leaf_jump, M.leaf_ret, THETA))
    print('\n== BLOCKS: PINNED = the pinned rules as written (a joined letE priced at its condition\'s prims, its bound code unwalked);')
    print('   WALKED = the same rules inside a joined letE\'s bound code (its ret leaves 0, the binding W(letE,0)); FLAGGED iff COST ≥ θ;')
    print('   decl ≥ ceil(WALKED/θ), a FLOOR on the stage-3 declarations the block needs (each SUMMARY uses its own reading)')
    for tag, lab, pc, wc, nj, nh, _ in rows:
        print('  b%-2d %-22s PINNED %9.0f %s  WALKED %9.0f %s  decl ≥ %d  joined %d  p≥4 %d' % (
            tag, lab, pc, 'FLAGGED' if pc >= THETA else '       ', wc, 'FLAGGED' if wc >= THETA else '       ',
            -(-int(wc) // THETA), nj, nh))
    for label, i in (('PINNED', 2), ('WALKED', 3)):
        fl = [r for r in rows if r[i] >= THETA]
        print('SUMMARY %s %s: %d blocks; sum %.0f; max %.0f (b%d); flagged %d%s; declarations ≥ %d' % (
            name, label, len(rows), sum(r[i] for r in rows), max(r[i] for r in rows), max(rows, key=lambda r: r[i])[0], len(fl),
            (' (' + ', '.join('b%d %s %.0f' % (r[0], r[1], r[i]) for r in fl) + ')') if fl else '',
            sum(-(-int(r[i]) // THETA) for r in rows)))
    print('\n  rules used beyond the measured classes:')
    for (k, p), (w, how) in sorted(M.used.items()):
        if (k, p) not in M.measured:
            print('  derived   %-9s prims %d  W %9.1f  (%s)' % (k, p, w, how))
    nj, nh = sum(r[4] for r in rows), sum(r[5] for r in rows)
    print('\n== LIMITS (they ride with every figure above)')
    print('LIMIT joined: %d letE with a non-ret bound code in %d blocks (row 558\'s form: select, gep-chain, poison-join and movechk'
          ' probes); bf-346 measured none; PINNED leaves the bound code unwalked and WALKED is an unmeasured rule. A stage-3'
          ' profile of the J stepper measures it.' % (nj, sum(1 for r in rows if r[4])))
    print('LIMIT trip: per BLOCK; a declaration that walks several blocks sums them (RESULTS-WEIGHTED-PLANNER read 1).')
    print('LIMIT p≥4: %d steps here at ≥ 4 prims, weighted by doubling, which overstated crc32 b4 (RESULTS-WEIGHTED-PLANNER read 2).' % nh)
    print('LIMIT stepper: the weights are vstepRSN\'s (SrcRN) on plain m2; this program has no Src file, so its stepper is unread.')
    print('LIMIT unseen: the kernel, a split\'s real cost, a guard decided TRUE, and anything a proof does besides walking.')
    return 0


def main(argv):
    if '--price' in argv:
        return price(argv[argv.index('--price') + 1])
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


# ---------------------------------------------------------------- selftest (row 787 step 4): each arm must go red on its mutant
def selftest():
    import contextlib
    import io
    import shutil
    import tempfile
    fails = []

    def arm(label, fn):
        try:
            ok = fn()
        except Exception as e:   # a missing function or a crash is this arm's FAIL, named, never a silent pass
            fails.append('%s raised %s: %s' % (label, type(e).__name__, str(e)[:120]))
            return
        if not ok:
            fails.append(label)

    def refused(fn, why=''):
        try:
            fn()
        except CP.Refuse as e:
            return why in str(e)   # the REASON is part of the arm: a refusal for another reason is not this guard
        return False

    M = Model()
    slot = ('fst', ('snd', ('snd', ('var', 'x'))))
    c2 = ('prim', 'eq', [('prim', 'add', [slot, ('int', 1)]), ('int', 0)])       # 2 prims: a guard the pinned rule DECIDES
    off2 = ('prim', 'add', [('prim', 'add', [slot, ('int', 1)]), ('int', -1)])   # 2 prims: an offset with a nested add
    ld = ('letOp', 'load', [('var', 'cv'), off2], 'v', ('ret', ('int', 0)))
    joined = ('letE', ('ite', c2, ('ret', ('int', 0)), ld), 'pj', ('ret', ('var', 'v')))
    joined0 = ('letE', ('ite', c2, ('ret', ('int', 0)), ('ret', ('int', 0))), 'pj', ('ret', ('var', 'v')))
    entry = [p for p in getattr(CP, 'EXTRA', []) if p[0] == 'cares_whole']
    # W1 a pinned program is scored by the default run, never priced
    arm('W1 --price m2 (a pinned program) was not refused as PINNED', lambda: refused(lambda: price_rows('m2'), 'PINNED'))
    # W2 a name nobody registered is refused
    arm('W2 --price of an unregistered name was not refused', lambda: refused(lambda: price_rows('nonesuch'), 'not registered'))
    # W3 the subject control in price mode: the registered term at its own file passes; one changed byte in a copy is refused
    def w3():
        if not entry or len(price_rows('cares_whole')[0]) != 56:
            return False
        d = tempfile.mkdtemp(prefix='wp-w3-')
        try:
            name, ll, flags, tl = entry[0]
            raw = bytearray(open(os.path.join(ROOT, tl), 'rb').read())
            i = raw.index(b'(.int 0)') + len(b'(.int ')   # one byte of the term: the first constant 0 becomes 1
            raw[i:i + 1] = b'1'
            bad = os.path.join(d, 'TL_bad.lean')
            open(bad, 'wb').write(bytes(raw))
            return refused(lambda: price_rows(name, (name, ll, flags, bad)), 'CP1')
        finally:
            shutil.rmtree(d)
    arm('W3 a TL file one byte off was not refused (or the registered term did not build 56 blocks)', w3)
    # W4 the WALKED reading prices the load inside a joined letE's bound code: exactly W(load, 2) more than without it
    arm('W4 the walked reading does not price the inner load',
        lambda: abs((M.cost(joined, walk=True) - M.cost(joined0, walk=True)) - M.W('load', 2)) < 1e-6)
    # W5 an inner ret returns into the letE (no block close); the PINNED reading is the pinned rule, unchanged
    arm('W5 an inner ret was priced as a block leaf, or the pinned letE rule moved',
        lambda: abs(M.cost(joined0, walk=True) - (M.entry + M.W('letE', 0) + M.W('ite', 2) + M.leaf_ret)) < 1e-6
        and abs(M.cost(joined0) - (M.entry + M.W('letE', 2) + M.leaf_ret)) < 1e-6)
    # W6 the scored run is byte-identical to its committed log
    def w6():
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(['weighted_planner.py'])
        return rc == 0 and buf.getvalue().encode('utf-8') == open(os.path.join(ROOT, 'logs', 'weighted-planner.out'), 'rb').read()
    arm('W6 the scored run differs from logs/weighted-planner.out', w6)
    # W7 the joined-letE count, two axes: the tree walk vs the committed Lean text's `(.letE (.ite`
    def w7():
        regs = getattr(CP, 'EXTRA', [])
        if not regs:
            return False
        for name, ll, flags, tl in regs:
            rows = price_rows(name)[0]
            if sum(r[4] for r in rows) != open(os.path.join(ROOT, tl), encoding='utf-8').read().count('(.letE (.ite'):
                return False
        return True
    arm('W7 the joined count differs from the Lean text', w7)
    print('SELFTEST %s: %d arm(s) failed%s' % ('PASS' if not fails else 'FAIL', len(fails), ''.join('\n  ' + f for f in fails)))
    return 0 if not fails else 1


if __name__ == '__main__':
    try:
        if sys.argv[1:2] == ['--selftest']:
            sys.exit(selftest())
        sys.exit(main(sys.argv))
    except (CP.Refuse, SCT.Refuse) as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
