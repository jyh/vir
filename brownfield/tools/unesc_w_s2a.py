#!/usr/bin/env python3
"""unesc_w_s2a.py — STATUS-vir row 821, PRICE-UNESC-W-0B step S2a: are sudo set_cmnd's fixed W-twin blocks b11..b28 the D6 packed
term's b1..b18 up to a SLOT MAP and the tag DISPATCH, arm by arm? No Lean. cares_whole_s2a.py's arm printer and normaliser (its
`arms`, `canon`, `norm_arm`), with two changes this pair needs:
- THE MAP is by (kind, slot), derived from T's two layouts, never typed: same-named slots of the same kind; D6's promoted
  `size.addr` to W's `size` and its moving `from.addr` to W's moving `from` (D6 receives `size` and `from` as parameters, W
  computes them); D6's buffer region `user_args` to W's heap cap; D6's `from` REGION to W's `s1` (see the dispatch). D6 slots
  with no W counterpart (`size`, `k` parameters, `k.addr`) are printed as unmapped. Every W slot outside the image is FRAME.
- THE DISPATCH is normalised: W's `letE (ite (t = 1) (… load [s1, o] …) (… (load [s1, -1]))) v rest`, T's K-way read through a
  tagged pointer, becomes `letE (ret <s1's cap>) cv (letOp load [cv, o] v rest)`, D6's capvar form of a load through one region.
  Only that shape (a tag test against 1 whose then-branch loads at an offset and whose last else loads at -1) is rewritten.
Under --in-tag the caller's pointer array holds TAGS, not addresses: the W program is not byte-for-byte sudo's caller.

usage: python3 -I tools/unesc_w_s2a.py [--show N]   (any cwd)
       python3 -I tools/unesc_w_s2a.py --selftest   (the arms that must go red)
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OFFSET = 10
W_FLAGS = dict(layer=True, nodefault=True, capvar=True, movechk=True, poison_join=True, heapcap=True, outtag=True, gepchain=True,
               intag=2, retheap=True)


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


S2A = load('cares_whole_s2a')
CP = S2A.CP
T = CP.T


def terms():
    dname, dll, dfl, dtl = [p for p in CP.EXTRA if p[0] == 'unesc_packed_fixed_mcvj'][0]
    dp, di, same, *_ = CP.build(dname, dll, dfl, dtl)
    if not same:
        raise CP.Refuse('T does not regenerate %s' % dtl)
    wp, wi, _ = T.translate(open(os.path.join(ROOT, 'object-SUDO/unescape_fixed_w.O0.ll')).read(), **W_FLAGS)
    want = open(os.path.join(ROOT, 'Brownfield/TL_unesc_w_fixed_mcvj.lean'), 'rb').read()
    if T.lean_file(wp, wi, 'unesc_w_fixed_mcvj').encode('utf-8') != want:
        raise CP.Refuse('T does not regenerate Brownfield/TL_unesc_w_fixed_mcvj.lean')
    return dp, di, wp, wi


def slot_map(di, wi):
    """D6 (kind, name) -> W label 'kind:name'; W labels; unmapped D6 slots."""
    wl = ['%s:%s' % kn for kn in wi['layout']]
    heap = [h for h, _ in wi.get('heapcap', [])]
    rename = {('slot', 'size.addr'): ('slot', 'size'), ('off', 'from.addr'): ('off', 'from')}
    m, unmapped = {}, []
    for kind, n in di['layout']:
        tgt = rename.get((kind, n), (kind, n))
        if kind == 'cap' and n not in [r for _, r in di['layout'] if _ == 'cap' and r == 'from'] and len(heap) == 1:
            tgt = ('cap', heap[0])   # D6's buffer region is W's heap cap
        if kind == 'cap' and n == 'from':
            tgt = ('cap', 's1')      # D6's one string region is the dispatch's normalised cap
        lab = '%s:%s' % tgt
        if lab in wl and kind != 'param':
            m['%s:%s' % (kind, n)] = lab
        else:
            unmapped.append('%s:%s' % (kind, n))
    return m, wl, unmapped


def _load_in(c):
    """The (cap operand, offset) of the one load in a dispatch branch: `letE (ret cap) cv (letOp load [var cv, o] …)` or a bare
    `letOp load [cap, o] …`."""
    if c[0] == 'letE' and c[1][0] == 'ret' and c[3][0] == 'letOp' and c[3][1] == 'load' and c[3][2][0] == ('var', c[2]):
        return c[1][1], c[3][2][1]
    if c[0] == 'letOp' and c[1] == 'load':
        return c[2][0], c[2][1]
    return None


def is_disp(d):
    if not (isinstance(d, tuple) and d and d[0] == 'ite' and d[1][0] == 'prim' and d[1][1] == 'eq' and d[1][2][1] == ('int', 1)):
        return None
    first = _load_in(d[2])
    last, j = d, 1
    while last[0] == 'ite':   # every branch j tests t = j and loads at the SAME offset (the region is j's: not compared here)
        br = _load_in(last[2])
        if br is None or br[1] != (first or (None, None))[1] or last[1] != ('prim', 'eq', [d[1][2][0], ('int', j)]):
            return None
        last, j = last[3], j + 1
    tail = _load_in(last)
    if first is None or tail is None or tail[1] != ('int', -1):
        return None
    return first


def _lets(c):
    """Every letE node of a term, in pre-order (for the selftest)."""
    if isinstance(c, list):
        for e in c:
            yield from _lets(e)
    elif isinstance(c, tuple) and c:
        if c[0] == 'letE':
            yield c
        for e in c:
            yield from _lets(e)


def undisp(c, n=None):
    """The rewrite; each new binder gets a fresh name per OCCURRENCE (cap_var's numbering: a rest copied into both arms of a
    plain --movechk probe binds a different cv in each copy, and canon numbers binders per block)."""
    n = [0] if n is None else n
    if isinstance(c, list):
        return [undisp(e, n) for e in c]
    if not isinstance(c, tuple) or not c:
        return c
    if c[0] == 'letE' and isinstance(c[2], str):
        hit = is_disp(c[1])
        if hit is not None:
            cap, o = hit
            cv = '%s_cv%d' % (c[2], n[0])
            n[0] += 1
            return ('letE', ('ret', cap), cv, ('letOp', 'load', [('var', cv), o], c[2], undisp(c[3], n)))
    return tuple(undisp(e, n) for e in c)


def compare(dp, di, wp, wi, pairs, show=0, normalise=True):
    m, wl, unmapped = slot_map(di, wi)
    dnames = [m.get('%s:%s' % kn, '?%s:%s' % kn) for kn in di['layout']]
    frame = set(wl) - set(m.values())
    dframe = {n for n in dnames if n.startswith('?')}   # D6's own slots with no W counterpart: dropped only when passed through
    db, wb = CP.blocks_of(dp, di), CP.blocks_of(wp, wi)
    rows, shown = [], 0
    for d, w in pairs:
        wbody = undisp(wb[w][2]) if normalise else wb[w][2]
        da = [S2A.norm_arm(st, lf, dnames, OFFSET, dframe) for st, lf in S2A.arms(S2A.canon(db[d][2]))]
        wa = [S2A.norm_arm(st, lf, wl, 0, frame) for st, lf in S2A.arms(S2A.canon(wbody))]
        eq = da == wa
        if not eq and shown < show:
            first = next(((k, a, b) for k, (a, b) in enumerate(zip(da, wa)) if a != b), ('arm count', len(da), len(wa)))
            print('  DIFF b%d %s vs b%d %s: %s' % (d, di['labels'][d], w, wi['labels'][w], repr(first)[:1200]))
            shown += 1
        rows.append((d, w, di['labels'][d], wi['labels'][w], len(da), len(wa), eq))
    return rows, m, unmapped, frame


def main(argv):
    if '--selftest' in argv:
        return selftest()
    show = int(argv[argv.index('--show') + 1]) if '--show' in argv else 0
    dp, di, wp, wi = terms()
    rows, m, unmapped, frame = compare(dp, di, wp, wi, [(d, d + OFFSET) for d in range(1, 19)], show)
    print('MAP (derived): %s; unmapped D6 slots: %s; FRAME (W slots the loop must pass through): %s'
          % (', '.join('%s->%s' % kv for kv in m.items()), unmapped or 'none', sorted(frame)))
    for d, w, ld, lw, na, nb, eq in rows:
        print('  D6 b%-2d %-18s W b%-2d %-18s arms %d/%d  %s' % (d, ld, w, lw, na, nb, 'EQUAL' if eq else 'DIFF'))
    ne = sum(1 for r in rows if r[6])
    print('S2a: %d of %d mapped blocks EQUAL up to the slot map and the dispatch; DIFF: %s' % (
        ne, len(rows), ', '.join('b%d/b%d' % (r[0], r[1]) for r in rows if not r[6]) or 'none'))
    print('LIMITS: cares_whole_s2a\'s (arm text as cut_planner prints it, short; bound names by BOUND); the dispatch is rewritten '
          'only in its exact shape, so a read T emits otherwise reads as a difference, never as an equality; the map is by '
          '(kind, name).')
    return 0


def selftest():
    fails = []
    dp, di, wp, wi = terms()
    m = slot_map(di, wi)[0]
    # T1 the map: D6's buffer region to W's heap cap, D6's from region to s1, the moving from to the moving from
    if m.get('cap:user_args') != 'cap:call' or m.get('cap:from') != 'cap:s1' or m.get('off:from.addr') != 'off:from':
        fails.append('T1 the map: %r' % m)
    # T2 the comparison can fail: a pair one block off (D6 b3 against W b14) DIFFERS
    if compare(dp, di, wp, wi, [(3, 14)])[0][0][6]:
        fails.append('T2 D6 b3 read EQUAL to W b14 (one block off)')
    # T3 the dispatch normaliser is load-bearing: D6 b3 / W b13 (while.cond, `*from`) EQUAL with it, DIFF without it
    w_ = compare(dp, di, wp, wi, [(3, 13)])[0][0][6]
    wo = compare(dp, di, wp, wi, [(3, 13)], normalise=False)[0][0][6]
    if not (w_ and not wo):
        fails.append('T3 b3/b13 is not EQUAL with the normaliser and DIFF without it (%s, %s)' % (w_, wo))
    # T4 the normaliser rewrites nothing that is not a dispatch: on D6's own term it is the identity
    if undisp(dp) != dp:
        fails.append('T4 undisp changed the D6 term, which has no dispatch')
    # T5 a PLANTED offset change inside one dispatch (every branch of W b22's first dispatch reads at o + 1) is a DIFF: the
    # normaliser does not hide what a read reads
    def bump(c, done):
        if isinstance(c, list):
            return [bump(e, done) for e in c]
        if not isinstance(c, tuple) or not c:
            return c
        if not done and c[0] == 'letE' and isinstance(c[2], str) and is_disp(c[1]) is not None:
            done.append(1)
            o = is_disp(c[1])[1]
            return ('letE', plant(c[1], o), c[2], c[3])
        return tuple(bump(e, done) for e in c)

    def plant(c, o):
        if isinstance(c, list):
            return [plant(e, o) for e in c]
        if isinstance(c, tuple) and c == o:
            return ('prim', 'add', [o, ('int', 1)])
        return tuple(plant(e, o) for e in c) if isinstance(c, tuple) else c
    wb = CP.blocks_of(wp, wi)
    done = []
    planted = bump(wb[22][2], done)
    old = CP.blocks_of
    try:
        CP.blocks_of = lambda p, i, nodefault=True: ([b if b[0] != 22 else (22, b[1], planted) for b in old(p, i, nodefault)]
                                                     if p is wp else old(p, i, nodefault))
        t5 = compare(dp, di, wp, wi, [(12, 22)])[0][0][6]
    finally:
        CP.blocks_of = old
    if not done or t5:
        fails.append('T5 a planted o + 1 in W b22\'s dispatch read EQUAL (planted: %s)' % bool(done))
    # T6 a dispatch whose second branch reads at a DIFFERENT offset is not a dispatch to the normaliser
    d0 = next(c[1] for c in _lets(wb[13][2]) if is_disp(c[1]) is not None)
    o0 = is_disp(d0)[1]
    bad = ('ite', d0[1], d0[2], ('ite', d0[3][1], plant(d0[3][2], o0), d0[3][3]))
    if is_disp(bad) is not None:
        fails.append('T6 a dispatch with a second branch at another offset was accepted as a dispatch')
    print('SELFTEST %s: %d arm(s) failed%s' % ('PASS' if not fails else 'FAIL', len(fails), ''.join('\n  ' + f for f in fails)))
    return 0 if not fails else 1


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except CP.Refuse as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
