"""STATUS-vir row 743 stages 0a+0b (PREDICTIONS-HARDENED-SJ-0): derive SumCopyFcvjProbe.lean and GreenSumCopyFcvJ.lean from the plain
files by ORDERED renames (each prints the tokens it touches; no plain name survives, asserted) and EXACT hand edits (each anchor
must occur exactly the stated number of times). The namespace SF becomes SFJ (free in the tree; a seat
card: a twin never redeclares the plain names). The plain proof steps block 4 BY HAND (mopR, ldL, ldR; no vrunV), so each of
T's two `--poison-join` statements there gets ONE hand step, `letIteT_rule` (StepJ), closed by the loop's own byte fact `hfi`
(both reads are f (p + (0 + i)): the source cell, and its copy read back from buf), followed by the plain proof's simp line.
usage: python3 -I tools/mk_sumcopy_fcvj.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('TL_sum_copy_fcv', 'TL_sum_copy_fcvj'), ('tl_sum_copy_fcv', 'tl_sum_copy_fcvj'), ('SumCopyFcvProbe', 'SumCopyFcvjProbe'),
           ('GreenSumCopyFcv', 'GreenSumCopyFcvJ'), ('Brownfield.SF', 'Brownfield.SFJ')]
SIMP = ('    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, '
        'FatF_subst, stL_subst, st0F_subst]\n')
STEP = ("    -- row 743: T's poison statement after the load: the cell is f (p + (0 + i)), a byte (hfi), so its test takes `ret 0`\n"
        "    refine letIteT_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hfi.1, hfi.2]) ?_\n" + SIMP)


def rename(text, label):
    print(label)
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(text) if old in x})
        print('  rename %r -> %r: %d in %s' % (old, new, text.count(old), toks))
        text = text.replace(old, new)
    for x in sorted(set(TOK.findall(text))):
        bad = (('sum_copy_fcv' in x and 'sum_copy_fcvj' not in x) or ('SumCopyFcvProbe' in x)
               or ('GreenSumCopyFcv' in x and 'GreenSumCopyFcvJ' not in x) or x == 'Brownfield.SF' or x.startswith('Brownfield.SF.'))
        assert not bad, (label, x)
    return text


def edit(text, old, new, count=1):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


# ---- 0a: the probe ----
p = rename(open(os.path.join(src_dir, 'Brownfield/SumCopyFcvProbe.lean')).read(), 'SumCopyFcvjProbe.lean')
p = edit(p, "  STATUS-vir row 593 stage 0a (PREDICTIONS-SUMCOPY-FCV0): sum_copy's `--cap-var --frame-cap` term",
         "  STATUS-vir row 743 stage 0a (PREDICTIONS-HARDENED-SJ-0 HS2; derived from SumCopyFcvProbe by asserted renames): sum_copy's\n"
         "  HARDENED (`--movechk --poison-join --movechk-formed`) `--cap-var --frame-cap` term")
open(os.path.join(out_dir, 'SumCopyFcvjProbe.lean'), 'x').write(p)

# ---- 0b: the value/safety proof ----
g = rename(open(os.path.join(src_dir, 'Brownfield/GreenSumCopyFcv.lean')).read(), 'GreenSumCopyFcvJ.lean')
g = edit(g, 'import Brownfield.SumCopyFcvjProbe\n', 'import Brownfield.SumCopyFcvjProbe\nimport Brownfield.S2B.StepJ\n')
g = edit(g, 'namespace Brownfield.SFJ\nopen VIRC VIRL1 VIRL2\n', 'namespace Brownfield.SFJ\nopen VIRC VIRL1 VIRL2\nopen Brownfield.SJ (letIteT_rule)\n')
g = edit(g, '/-\n', '/-\n  [row 743 stage 0b, PREDICTIONS-HARDENED-SJ-0: DERIVED from GreenSumCopyFcv.lean by tools/mk_sumcopy_fcvj.py: asserted renames '
         '(namespace SF → SFJ), StepJ imported, and ONE `letIteT_rule` step at each of block 4\'s two poison statements]\n', 1)
# the source read: ldL, then the plain simp; the poison statement follows
g = edit(g, '    refine ldL (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_\n' + SIMP,
         '    refine ldL (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_\n' + SIMP + STEP)
# the read-back of buf[i]: ldR, then the plain simp with update_self; the poison statement follows
RB = ('    refine ldR (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_\n'
      '    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,\n'
      '      Function.update_self, FatF_subst, stL_subst, st0F_subst]\n')
g = edit(g, RB, RB + STEP)
assert g.count('letIteT_rule rfl') == 2
open(os.path.join(out_dir, 'GreenSumCopyFcvJ.lean'), 'x').write(g)
print('letIteT_rule steps:', g.count('letIteT_rule rfl'), ' lines:', g.count('\n'))
