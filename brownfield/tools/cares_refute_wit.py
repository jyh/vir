#!/usr/bin/env python3
"""cares_refute_wit.py — STATUS-vir row 709 step 3 (PREDICTIONS-CARES-REFUTE): the census witness for p1's refutation at L2, and
T's reference-interpreter figures for every kernel run the refutation makes, derived here from the census's own functions and
T's own terms (nothing typed).

The witness: the smallest name, by (length, bytes), of tools/cares_native.py's population on which `ends_esc` holds (the
CVE's class; RESULTS-CARES-NATIVE CN1: 191 names). The tool refuses unless that population has exactly 191 bug names and the
witness is the only bug name of its length.

The store is RefuteUnesc's `wst bs Lu` with bs = the witness's bytes and its NUL (name, at cap 0, |bs| cells) and Lu cells for
the room (q0, at cap |bs|, zeros). The runs, each by T's interpreter on T's layer term (poison off, nodefault on, movechk on;
cares_native's flags):
  count   p1's count (cares_count) on name: its value is p1's room, LqC; it must equal cares_native.count_p1.
  size    p2's size (cares_size_fixed) on name: its value is p2's room, LpC; it must equal cares_native.size_p2.
  p1@Lq   p1's writer (cares_encode) in p1's room: must STICK at a load of (cap |bs|, i) for some i (the movechk probe).
  p2@Lp   p2's writer (cares_encode_fixed) in p2's room: must finish; its return is NeedC, the bytes the writer writes.
  p1@Need p1's writer in a room of NeedC: must finish with return NeedC.
  p2@Lq   p2's writer in p1's room: reported as it falls (the writers differ only in `len`'s type, ERRATUM E1).
Each line prints the outcome and T's step count. The kernel's fuel is pinned from these steps in the predictions, never here.

usage: cares_refute_wit.py OUT.lean   (OUT must not exist; writes the witness as Lean data in namespace Brownfield.CR)
Exit 0 iff every check above holds.
"""
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import cares_native as CN   # noqa: E402
import cares_xm_native as X   # noqa: E402

FL = dict(poison=False, layer=True, nodefault=True, movechk=True)


def term(T, f):
    return T.translate(open(os.path.join(X.obj, f)).read(), **FL)[0]


def run(T, prog, bs, lu, writer):
    nb = len(bs)
    H = {j: b for j, b in enumerate(bs)}
    H.update({nb + j: 0 for j in range(lu)})
    args = {'q0': ('cap', nb), 'name': ('cap', 0)} if writer else {'name': ('cap', 0)}
    return T.interp(prog, args, {'H': H, 'R': {0: nb, nb: lu}})


def show(tag, r):
    if r[0] == 'done':
        return '%s: done %r at step %d' % (tag, r[1], r[2])
    if r[0] == 'stuck':
        return '%s: stuck (%s) at step %d' % (tag, r[1], r[2])
    return '%s: %r' % (tag, r)


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    out = argv[1]
    if os.path.exists(out):
        raise SystemExit('refused: %s exists' % out)
    pop = CN.names()
    bug = [nm for nm in pop if CN.ends_esc(nm)]
    print('population: %d names; names with endsEsc: %d' % (len(pop), len(bug)))
    if len(bug) != 191:
        raise SystemExit('refused: RESULTS-CARES-NATIVE CN1 reads 191 bug names')
    w = min(bug, key=lambda nm: (len(nm), nm))
    same = [nm for nm in bug if len(nm) == len(w)]
    print('witness: %r (bytes %r); bug names of its length: %d' % (''.join(map(chr, w)), w, len(same)))
    if len(same) != 1:
        raise SystemExit('refused: the witness is not the only bug name of its length')
    bs = w + [0]
    z = len(w)   # the first (and only) zero of bs
    T = X.load_T()
    pc, ps = term(T, 'cares_count.O0.ll'), term(T, 'cares_size_fixed.O0.ll')
    pw1, pw2 = term(T, 'cares_encode.O0.ll'), term(T, 'cares_encode_fixed.O0.ll')
    ok = True
    rc = run(T, pc, bs, 1, False)
    print(show('count (p1 size)', rc))
    lq = rc[1][2] if rc[0] == 'done' and rc[1][:2] == ('bits', 32) else None
    rs = run(T, ps, bs, 1, False)
    print(show('size (p2 size)', rs))
    lp = rs[1][2] if rs[0] == 'done' and rs[1][:2] == ('bits', 64) else None
    if lq != CN.count_p1(w) or lp != CN.size_p2(w):
        print('FAIL: the size terms disagree with cares_native (count_p1 %d, size_p2 %d)' % (CN.count_p1(w), CN.size_p2(w)))
        return 1
    r1 = run(T, pw1, bs, lq, True)
    print(show('p1 writer in p1 room (Lq = %d)' % lq, r1))
    m = re.fullmatch(r'load index fault p=(\d+) i=(-?\d+)', r1[1]) if r1[0] == 'stuck' else None
    if not m or int(m.group(1)) != len(bs):
        print('FAIL: p1 in its room does not stick at a load of the room (cap %d)' % len(bs))
        ok = False
    r2 = run(T, pw2, bs, lp, True)
    print(show('p2 writer in p2 room (Lp = %d)' % lp, r2))
    need = T._sx(r2[1][2], 32) if r2[0] == 'done' and r2[1][:2] == ('bits', 32) else None
    if need is None or need < 1:
        print('FAIL: p2 in its room does not finish with a positive return')
        return 1
    r3 = run(T, pw1, bs, need, True)
    print(show('p1 writer in a room of the writer\'s need (%d)' % need, r3))
    if not (r3[0] == 'done' and r3[1][:2] == ('bits', 32) and T._sx(r3[1][2], 32) == need):
        print('FAIL: p1 in a room of %d does not finish with %d' % (need, need))
        ok = False
    r4 = run(T, pw2, bs, lq, True)
    print(show('p2 writer in p1 room (Lq = %d)' % lq, r4))
    mo1, mo2 = X.model(w, lq), X.model(w, lp)
    print('model (cares_xm_native): p1 room %r; p2 room %r' % (mo1, mo2))
    print('steps: max over the six runs = %d' % max(r[2] for r in (rc, rs, r1, r2, r3, r4)))
    if not ok:
        return 1
    src = ['/- GENERATED by brownfield/tools/cares_refute_wit.py (STATUS-vir row 709 step 3). Do not edit; regenerate. The',
           '  census witness (the smallest name of cares_native.py\'s population with endsEsc, the only one of its length), its',
           '  bytes with the NUL (`bC`), the zero\'s offset (`zC`), p1\'s room (`LqC`, cares_count\'s value by T\'s interpreter, equal',
           '  to cares_native.count_p1), p2\'s room (`LpC`, cares_size_fixed\'s value) and the writer\'s need (`NeedC`, p2\'s',
           '  writer\'s return in p2\'s room). -/',
           '',
           'namespace Brownfield.CR',
           '',
           '/-- The name `%s` with its NUL. -/' % ''.join(map(chr, w)),
           'def bC : List Int := [%s]' % ', '.join(str(b) for b in bs),
           'def zC : Int := %d' % z,
           'def LqC : Nat := %d' % lq,
           'def LpC : Nat := %d' % lp,
           'def NeedC : Nat := %d' % need,
           '',
           'end Brownfield.CR',
           '']
    open(out, 'x', encoding='utf-8').write('\n'.join(src))
    print('wrote %s' % out)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
