"""row 863: the M2 OBJECT of record (object-MUSL/dn_expand_m2.c and its .O0.ll) against row 861's pinned model, natively and by T.

usage (from brownfield/): python3 -I object-MUSL/dn_m2_agree_863.py BUILD_DIR [--t-ll FILE] [--predict]
  BUILD_DIR   outside the tree; must not exist
  --t-ll FILE T reads FILE instead of object-MUSL/dn_expand_m2.O0.ll: the CONTROL is object-MUSL/dn_expand.O0.ll (v1.1.1's IR)
              against M2's native, which must disagree on exactly the cases where the model's p1 and M2 differ (`predicted`)
  --predict   the MODEL only (no compiler, no T): prints that predicted count and M2's predicted outcome counts, then stops
Everything is IMPORTED, never copied: the population is tools/musl_fix_candidates.py's `cases` (object-MUSL/dn_census.py's 611 +
its EXTRA 5); the model is its `model` at M2's features; the native build is its `build`, here on the OBJECT's bytes (the file
dn_expand_m2.c as dn_v1, linked with dn_native.c), run by dn_census.run; T's mode is tools/cut_planner.py's EXTRA entry `dn_m2_j`
(and must equal `dn_v1_j`'s, the mode of v1.1.1's term); T's outcome and the match are dn_t_agree.py's `t_outcome` and `agree`.
Prints native outcomes, model-vs-native mismatches, T intake, T outcomes and T-vs-native disagreements. rc 1 on any mismatch or
disagreement (so the control's run exits 1 by design; its verdict is its count against `predicted`)."""
import hashlib
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OBJ_C, OBJ_LL = os.path.join(HERE, 'dn_expand_m2.c'), os.path.join(HERE, 'dn_expand_m2.O0.ll')


def load(path, name, argv=None):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def outcome_kind(o):
    if o[0] == 'RET':
        return 'RET>=0' if o[1] >= 0 else 'RET-1'
    return o[0]


def counts(xs):
    d = {}
    for x in xs:
        d[x] = d.get(x, 0) + 1
    return ', '.join('%s %d' % kv for kv in sorted(d.items()))


def main(argv):
    if len(argv) < 2 or argv[1].startswith('--'):
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        return 2
    out = argv[1]
    if os.path.exists(out):
        print('BUILD_DIR %s exists' % out, file=sys.stderr)
        return 2
    os.makedirs(out)
    mfc = load(os.path.join(ROOT, 'tools', 'musl_fix_candidates.py'), 'musl_fix_candidates')
    dnc = load(os.path.join(HERE, 'dn_census.py'), 'dn_census', ['dn_census.py', out])
    rows = [c for c in mfc.CANDIDATES if c[0] == 'M2']
    assert len(rows) == 1, rows
    f = rows[0][1]
    cs = mfc.cases(dnc)
    model = [mfc.model(f, msg, src, space) for _n, msg, src, space in cs]
    p1 = [mfc.model(mfc.P1, msg, src, space) for _n, msg, src, space in cs]
    pred = sum(1 for a, b in zip(model, p1) if a != b)
    print('population: dn_census %d + EXTRA %d = %d cases' % (len(cs) - len(mfc.EXTRA), len(mfc.EXTRA), len(cs)))
    print('model M2 outcomes: %s' % counts(outcome_kind(o) for o in model))
    print('predicted for the control (model p1 != model M2): %d of %d' % (pred, len(cs)))
    if '--predict' in argv:
        return 0
    src_text = open(OBJ_C, encoding='utf-8').read()
    if src_text != mfc.patched('M2', rows[0][2]):
        print('REFUSED: %s is not musl_fix_candidates.patched(M2)' % OBJ_C)
        return 1
    if not mfc.build(dnc, out, 'M2', src_text):
        print('REFUSED: clang could not emit IR for the object in BUILD_DIR')
        return 1
    dnc.B = out
    nat = [dnc.run('v1', msg, src, space) for _n, msg, src, space in cs]
    mm = 0
    for (name, _msg, src, space), o, m in zip(cs, nat, model):
        if o != m:
            mm += 1
            if mm <= 12:
                print('  MISMATCH %s src=%d space=%d native=%s model=%s' % (name[:40], src, space, dnc.show(o), dnc.show(m)))
    print('native (object %s) outcomes: %s' % (os.path.relpath(OBJ_C, ROOT), counts(outcome_kind(o) for o in nat)))
    print('model vs native: %d mismatches of %d' % (mm, len(cs)))
    T = load(os.path.join(ROOT, 'tools', 'llvm2s1.py'), 'T')
    dta = load(os.path.join(HERE, 'dn_t_agree.py'), 'dn_t_agree')
    cp = load(os.path.join(ROOT, 'tools', 'cut_planner.py'), 'cut_planner')
    ex = {p[0]: p for p in cp.EXTRA}
    flags = ex['dn_m2_j'][2]
    if flags != ex['dn_v1_j'][2]:
        print('REFUSED: cut_planner EXTRA dn_m2_j flags differ from dn_v1_j\'s')
        return 1
    ll = argv[argv.index('--t-ll') + 1] if '--t-ll' in argv else OBJ_LL
    print('T: tools/llvm2s1.py sha256/16 %s on %s; mode = cut_planner EXTRA dn_m2_j {%s}; fuel %d' % (
        hashlib.sha256(open(os.path.join(ROOT, 'tools', 'llvm2s1.py'), 'rb').read()).hexdigest()[:16],
        os.path.relpath(os.path.abspath(ll), ROOT), ', '.join('%s=%s' % (k, v) if not isinstance(v, bool) else k
                                                               for k, v in flags.items() if v), dta.FUEL))
    try:
        prog, _info, _ = T.translate(open(ll).read(), **flags)
    except T.Reject as e:
        print('T intake: REFUSED (%s)' % str(e)[:160])
        return 1
    tk, dis = [], 0
    for (name, msg, src, space), o in zip(cs, nat):
        t = dta.t_outcome(T, prog, msg, src, space)
        tk.append(outcome_kind(t) if t[0] in ('RET', 'HANG') else t[0])
        if not dta.agree(o, t):
            dis += 1
            if dis <= 12:
                print('  T DISAGREES %s native=%s T=%s' % (name[:40], dnc.show(o), t if t[0] != 'RET' else t[:2]))
    print('T intake: ACCEPTED; T outcomes: %s; T disagrees with native on %d of %d' % (counts(tk), dis, len(cs)))
    print('DONE: rc %d' % (1 if mm or dis else 0))
    return 1 if mm or dis else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
