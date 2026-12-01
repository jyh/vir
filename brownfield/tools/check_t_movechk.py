#!/usr/bin/env python3
"""check_t_movechk.py — row 536 (PREDICTIONS-T-MOVECHK MC1, MC2, MC4, MC5): T's moving-slot check, measured against C's rule.

usage: check_t_movechk.py PATH_TO_llvm2s1.py [--census] [--adler]      (rc 0 every arm agrees; 1 otherwise)

FIXTURES (always): probes/movechk/mc_*.O0.ll in all 8 modes (poison, layer, nodefault). A T whose `translate` takes `movechk` runs
with movechk=True; an older T runs its default term and says so. The expected outcome is DERIVED from each fixture's C source, not
from T: the moves `p += K;` / `p -= K;` are walked over a 16-cell region by C's rule (a pointer must stay in [0, 16], one past the
end included), so the first move that leaves it is a FAULT at the probe index o' - 1; otherwise the result is the cell `*p` reads,
whose value is (37 j + 11) mod 256.
--census (MC4; row 538): every .ll under object/, object-ADLER/ and probes/ x 8 modes, movechk on against off. Their TERMS must differ EXACTLY on
the accepted pairs for which T reports a probe emitted (info['movechk']; row 536 read an 'off' slot, which a C4 copy also has).
--adler (MC5): adler32_z in --layer --no-default, movechk on against off, block by block; prints the tags that differ.
"""
import glob
import inspect
import importlib.util
import itertools
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
HAS = 'movechk' in inspect.signature(T.translate).parameters
MODES = list(itertools.product((False, True), repeat=3))
R = 16
H = {j: (37 * j + 11) % 256 for j in range(R)}


def tr(text, mode, mc):
    kw = dict(poison=mode[0], layer=mode[1], nodefault=mode[2])
    if HAS:
        kw['movechk'] = mc
    return T.translate(text, **kw)


def expect(csrc):
    """C's rule over the fixture's moves: ('fault', i) at the first pointer outside [0, R], else ('cell', o)."""
    o = 0
    for sign, k in re.findall(r'p ([+-])= (\d+);', csrc):
        o += int(k) if sign == '+' else -int(k)
        if not (0 <= o <= R):
            return ('fault', o - 1)
    return ('cell', o) if 0 <= o < R else ('fault', o)


bad = 0
print('T=%s movechk=%s' % (sys.argv[1], 'yes' if HAS else 'NO (this T has no movechk: its default term)'))
for f in sorted(glob.glob(os.path.join(root, 'probes', 'movechk', 'mc_*.O0.ll'))):
    nm = os.path.basename(f)[:-len('.O0.ll')]
    want = expect(open(os.path.join(os.path.dirname(f), nm + '.c')).read())
    for mode in MODES:
        try:
            prog = tr(open(f).read(), mode, True)[0]
        except T.Reject as e:
            print('%s %s: REJECTED: %s' % (nm, mode, e))
            bad += 1
            continue
        r = T.interp(prog, {'p': ('cap', 0)}, {'H': dict(H), 'R': {0: R}})
        if want[0] == 'fault':
            ok = r[0] == 'stuck' and ('load index fault p=0 i=%d' % want[1]) in r[1]
        else:
            ok = r[0] == 'done' and r[1] in (('int', H[want[1]]), ('bits', 32, H[want[1]]))
        bad += 0 if ok else 1
        print('%s %s: want %r, got %r %s' % (nm, mode, want, r[:2], 'AGREE' if ok else 'DIFFER'))

if '--census' in sys.argv:
    if not HAS:
        print('census: REFUSED: this T has no movechk')
        sys.exit(1)
    files = sorted(glob.glob(os.path.join(root, 'object', '*.ll')) + glob.glob(os.path.join(root, 'object-ADLER', '*.ll'))
                   + glob.glob(os.path.join(root, 'probes', '**', '*.ll'), recursive=True))
    n = acc = moving = diff = mism = 0
    for f in files:
        text = open(f).read()
        for mode in MODES:
            n += 1
            res = []
            for mc in (False, True):   # row 538: the TERM only (a label in info is not a probe)
                try:
                    res.append(('ok', repr(tr(text, mode, mc)[0])))
                except T.Reject as e:
                    res.append(('rej', str(e)))
            d = res[0] != res[1]
            mv = False
            if res[0][0] == 'ok':
                acc += 1
                mv = 'movechk' in tr(text, mode, True)[1]   # row 538: T reports a probe emitted (was: any `off` slot)
            moving += mv
            diff += d
            if d != mv:
                mism += 1
                print('census MISMATCH %s %s: differs=%s moving=%s' % (os.path.relpath(f, root), mode, d, mv))
    print('census: %d files x 8 modes = %d runs (%d accepted, %d with a moving slot); %d differ; %d mismatches'
          % (len(files), n, acc, moving, diff, mism))
    bad += mism

if '--adler' in sys.argv:
    if not HAS:
        print('adler: REFUSED: this T has no movechk')
        sys.exit(1)
    text = open(os.path.join(root, 'object-ADLER', 'adler32_z.O0.ll')).read()
    blocks = T.parse(text)[3]

    def bodies(mc):
        prog, info, _ = T.translate(text, layer=True, nodefault=True, movechk=mc)
        sp = prog
        while sp[0] == 'letOp':
            sp = sp[4]
        disp, out = sp[1][3], []
        while disp[0] == 'ite' and disp[1][0] == 'prim' and disp[1][1] == 'eq' and disp[1][2][0] == ('fst', ('var', 'x')):
            out.append((disp[1][2][1][1], disp[2]))
            disp = disp[3]
        out.append((len(out), disp))   # --no-default: the last block's body ends the chain
        return out, info
    (b0, i0), (b1, i1) = bodies(False), bodies(True)
    same_layout = i0['layout'] == i1['layout']
    tags = [t for (t, x), (_, y) in zip(b0, b1) if x != y]
    print('adler: %d dispatcher bodies (%d blocks in the IR), layout equal %s; differing tags %s = %s'
          % (len(b1), len(blocks), same_layout, tags, [blocks[t][0] for t in tags]))
    bad += 0 if same_layout and len(b0) == len(b1) else 1
sys.exit(1 if bad else 0)
