"""STATUS-vir row 750, crc32_z (family Cv) HARDENED stage 0 (PREDICTIONS-HARDENED-CJ-0; DESIGN-CRC32-HARDENED §3-4): derive
S2B/StepJC.lean (the macros `vstepCJ`/`vrunCJ` over GreenCrc32's `vstepC`, `vstepCVJ`/`vrunCVJ` over GreenCrc32V's `vstepCV`,
each then StepJ's `letIteT_rule`, as StepJB builds `vstepJ` (row 748); and for stage 3 `vstepRJ`/`vrunRJ` over SrcR's `vstepR`,
then StepJ's `srcR_pj` and `srcR_ret`, as StepJ builds `vstepRSNJ`), GreenCrc32CvJ.lean (safety) and GreenCrc32CvJV.lean (the
value) from GreenCrc32Cv/GreenCrc32CvV by ORDERED token renames (each prints the tokens it touches; no plain name survives,
asserted) and EXACT edits (each anchor at its stated count): `vrunCJ`/`vrunCVJ` for `vrunC`/`vrunCV`; the byte premise `hbyte`
(every cell of buf's region a byte) as the FIRST explicit binder of every lemma that reads or calls one that reads, and on both
claims, passed at every call; the byte facts in both forms (`b + o` beside `b + (o + 0)`, then `b + (o + 1)` … `b + (o + 7)`: 9
per block-4 trip, 2 for block 7's read); the design's (R): block 4's trip out of the loop lemma `v3` into its own `v4body`
(adler's `b24body` shape); and, with --budget N --reading R DECL (repeatable), a DISCLOSED `set_option maxHeartbeats N in` before
DECL's docstring. Namespaces Brownfield.CVS/CVV become CVSJ/CVVJ (free in the tree). Template: tools/mk_adler_cvj.py (row 748).
usage: python3 -I tools/mk_crc32_cvj.py [--budget N --reading R DECL]... BROWNFIELD_DIR OUT_DIR
       (OUT_DIR/<name>.lean and OUT_DIR/S2B/StepJC.lean opened 'x')"""
import os
import re
import sys

args = sys.argv[1:]
budgets = []
while args[:1] == ['--budget']:
    budgets.append((args[1], args[3], args[4]))
    args = args[5:]
src_dir, out_dir = args
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
WHOLE = [('GreenCrc32Cv', 'GreenCrc32CvJ')]
RULES = [(re.compile(r'Cv(?![A-Za-z])'), 'Cvj'), (re.compile(r'(?<![a-z])cv(?![a-z])'), 'cvj'),
         (re.compile(r'CVS(?![A-Za-z0-9])'), 'CVSJ'), (re.compile(r'CVV(?![A-Za-z0-9])'), 'CVVJ')]
HB = '(hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)'


def ren_tok(x):
    if x.endswith('.py') or x.endswith('.lean'):
        return x
    for old, new in WHOLE:
        x = x.replace(old, new)
    for rx, new in RULES:
        x = rx.sub(new, x)
    return x


def stale(x):
    if x.endswith('.py') or x.endswith('.lean'):
        return False
    return bool(re.search(r'GreenCrc32Cv(?!J)', x) or re.search(r'Cv(?![A-Za-z])', x)
                or re.search(r'(?<![a-z])cv(?![a-z])', x) or re.search(r'CVS(?![A-Za-z0-9])', x)
                or re.search(r'CVV(?![A-Za-z0-9])', x))


def rename(text, label):
    touched = {}

    def sub(m):
        y = ren_tok(m.group(0))
        if y != m.group(0):
            touched[m.group(0)] = y
        return y
    t = TOK.sub(sub, text)
    print('%s: %d tokens renamed: %s' % (label, len(touched), sorted(touched)))
    again = sorted({x for x in TOK.findall(t) if ren_tok(x) != x and x not in touched.values()})
    assert not again, (label, 'would rename again', again)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (label, left)
    return t


def edit(text, old, new, count=1):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


def calls(text, head, count):
    """`head ` -> `head hbyte ` at exactly `count` call sites (a name boundary on the left)."""
    pat = re.compile(r'(?<![A-Za-z0-9_.])' + re.escape(head) + ' ')
    n = len(pat.findall(text))
    assert n == count, 'calls of %r: %d (expected %d)' % (head, n, count)
    return pat.sub(head + ' hbyte ', text)


def binder(text, name):
    return edit(text, 'theorem %s (' % name, 'theorem %s %s\n    (' % (name, HB))


def claim(text, name):
    pat = re.compile(r'(theorem ' + re.escape(name) + r' [^\n]*?\(fb fg : Int → Int\)) ')
    assert len(pat.findall(text)) == 1, name
    return pat.sub(lambda m: m.group(1) + '\n    ' + HB + '\n    ', text)


def facts(indent, offs):
    out = []
    for nm, e in offs:
        out.append('%shave %s : 0 ≤ fb (b + %s) ∧ fb (b + %s) ≤ 255 := hbyte %s (by omega) (by omega)\n' % (indent, nm, e, e, e))
    return ''.join(out)


def budget_text(decl):
    for bud, reading, d in budgets:
        if d == decl:
            return '-- row 750 (A): a disclosed budget, measured need %s\nset_option maxHeartbeats %s in\n' % (reading, bud)
    return ''


# bf-636 (the first dry measurement): crc32's `*buf++` reads round k at a LEFT-NESTED offset (T's term: `o`, `o + 1`,
# `(o + 1) + 1`, …; tools/poison_census.py's operands), not at `o + k` as adler's DO16 does, so the folded facts alone stopped
# the steppers at round 3. Each address is given in BOTH forms, as T writes it and folded (the stepper's simp form unmeasured);
# block 7 reads at bare `o`.
ONE_O = [('hbo', 'o')]
TRIP_O = [('hbo', 'o'), ('hb1', '(o + 1)')]
for _k in range(2, 8):
    TRIP_O += [('hb%dn' % _k, '(o' + ' + 1' * _k + ')'), ('hb%d' % _k, '(o + %d)' % _k)]
HARD = ("Row 750 (%s): the HARDENED crc32_z (T's `--cap-var --poison-join` term: a read of a buf cell that is not a byte\n"
        "  FAULTS): the plain claim plus `hbyte`, every cell of buf's region a byte. The plain:\n  ")
PROV = ("  STATUS-vir row 750 stage %s (PREDICTIONS-HARDENED-CJ-0 %s): %s.lean under asserted renames (CVS → CVSJ, CVV → CVVJ,\n"
        "  Cv → Cvj, cv → cvj), then by hand (tools/mk_crc32_cvj.py): `%s` for `%s`, so T's `--poison-join` statements are\n"
        "  stepped with no hand step; the BYTE premise `hbyte` %s; the byte facts at each read's address in context before the\n"
        "  stepper reaches it.%s The plain text follows.\n")

os.makedirs(os.path.join(out_dir, 'S2B'), exist_ok=True)
STEPJC = '''/-
  STATUS-vir row 750 (PREDICTIONS-HARDENED-CJ-0 HE2): the hardened twins of crc32's three steppers, each its stepper first, then
  StepJ's alternatives for a `--poison-join` statement: `vstepCJ` (GreenCrc32's `vstepC`) and `vstepCVJ` (GreenCrc32V's
  `vstepCV`) take it by `letIteT_rule`, its test closed by `simp … <;> vomega` over the CONTEXT (the byte facts at the read's
  address must be there), as StepJB builds `vstepJ` (row 748); `vstepRJ` (SrcR's `vstepR`, stage 3) takes it by `srcR_pj` and
  closes its else arm's `ret` by `srcR_ret`, as StepJ builds `vstepRSNJ`. Generated by tools/mk_crc32_cvj.py. Macros only: no
  declaration.
-/
import Brownfield.GreenCrc32V
import Brownfield.S2B.StepJ
import Brownfield.S2B.SrcR

namespace Brownfield
open VIRC VIRL1 VIRL2

macro "vstepCJ" : tactic => `(tactic| first
  | vstepC
  | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1] <;> vomega)))

syntax "vrunCJ " ident : tactic
macro_rules
  | `(tactic| vrunCJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepCJ; try vnorm $h))))

macro "vstepCVJ" : tactic => `(tactic| first
  | vstepCV
  | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1] <;> vomega)))

syntax "vrunCVJ " ident : tactic
macro_rules
  | `(tactic| vrunCVJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepCVJ; try vnorm $h))))

macro "vstepRJ" : tactic => `(tactic| first
  | vstepR
  | refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) ?_ ?_
  | exact Brownfield.SR.srcR_ret (Brownfield.SR.inR_of_noPrim rfl))

syntax "vrunRJ " ident : tactic
macro_rules
  | `(tactic| vrunRJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRJ; try vnorm $h))))

end Brownfield
'''
open(os.path.join(out_dir, 'S2B', 'StepJC.lean'), 'x').write(STEPJC)

# ---- 0b: the safety proof (GreenCrc32CvJ): v6 reads block 7; v4body (NEW) one block-4 trip ----
g = rename(open(os.path.join(src_dir, 'Brownfield/GreenCrc32Cv.lean')).read(), 'GreenCrc32CvJ.lean')
assert g.startswith('/-\n')
g = '/-\n' + PROV % ('0b', 'HE3', 'GreenCrc32Cv', 'vrunCJ', 'vrunC', 'on v6, v4body, v3, v0 and the claim, passed at every call',
                     ' Block 4\'s trip, inline in the\n  plain v3, is its own lemma v4body (DESIGN-CRC32-HARDENED (R)).') + g[3:]
g = edit(g, 'import Brownfield.TL_crc32_cvj\n', 'import Brownfield.TL_crc32_cvj\nimport Brownfield.S2B.StepJC\n')
g = edit(g, 'vrunC FatCvj_subst', 'vrunCJ FatCvj_subst', 11)
for nm in ['v6', 'v3', 'v0']:
    g = binder(g, nm)
g = calls(g, 'v6 b t Lb fb ft', 1)
g = calls(g, 'v3 b t Lb fb ft', 1)
g = calls(g, 'v0 b g Lb fb fg', 1)
g = claim(g, 'crc32_cvj_safe')
a = "    unfold TCvj; refine goCvj 6 rfl rfl rfl ?_; vrunCJ FatCvj_subst\n    refine goCvj 7 rfl rfl rfl ?_;"
g = edit(g, a, "    -- row 750: block 7 reads buf[o + 0]\n" + facts('    ', ONE_O) + a)
V4 = (budget_text('v4body') +
      "/-- ONE trip of the unrolled loop (block 4: `len -= 8`, eight rounds at o … o+7), into block 3 at o + 8. Its own declaration\n"
      "  (row 750, DESIGN-CRC32-HARDENED (R)): the plain v3 stepped this trip inline; hardened, it carries 8 statements more. -/\n"
      "theorem v4body " + HB + "\n"
      "    (c l rv ca la : BitVec 64) (o : Int) (ho : 0 ≤ o) (hoL : o + 8 ≤ Lb)\n"
      "    (H3 : ∀ (ca' : BitVec 64) (o' : Int), o' = o + 8 → TCvj b t Lb fb ft 3 c l rv ca' (la - 8#64) o') :\n"
      "    TCvj b t Lb fb ft 4 c l rv ca la o := by\n"
      "  -- row 750: block 4 reads buf[o + 0] … buf[o + 7]\n" + facts('  ', TRIP_O) +
      "  unfold TCvj; refine goCvj 4 rfl rfl rfl ?_; vrunCJ FatCvj_subst\n"
      "  refine jCvj (H3 _ _ ?_) rfl rfl\n"
      "  omega\n\n")
anchor3 = "/-- The unrolled `while (len >= 8)` (blocks 3, 4; exit 5 → 6): o + la = len0. -/\ntheorem v3"
g = edit(g, anchor3, V4 + "/-- The unrolled `while (len >= 8)` (blocks 3, 4, the trip by v4body; exit 5 → 6): o + la = len0. -/\n"
         "theorem v3")
g = edit(g, "      refine goCvj 4 rfl rfl rfl ?_; vrunCJ FatCvj_subst\n      refine jCvj (ih _ ?_ _ _ _ rfl (by omega) ?_) rfl rfl\n",
         "      refine jCvj (v4body b t Lb fb ft hbyte c l rv ca la o ho (by omega) (fun _ o' ho' => ?_)) rfl rfl\n"
         "      subst ho'\n      refine ih _ ?_ _ _ _ rfl (by omega) ?_\n")
g = edit(g, "/-- CC2: zlib's original crc32_z is memory-safe", "/-- " + HARD % 'HE3' + "CC2: zlib's original crc32_z is memory-safe")
g = edit(g, '#print axioms Brownfield.CVSJ.v3\n', '#print axioms Brownfield.CVSJ.v3\n#print axioms Brownfield.CVSJ.v4body\n')
assert 'vrunC ' not in g
open(os.path.join(out_dir, 'GreenCrc32CvJ.lean'), 'x').write(g)
print('safety: hbyte', g.count('hbyte'), ' vrunCJ', g.count('vrunCJ'), ' facts', g.count(' ≤ 255 := hbyte'))

# ---- 0c: the value (GreenCrc32CvJV): u4 one block-4 trip, u6 reads block 7 ----
v = rename(open(os.path.join(src_dir, 'Brownfield/GreenCrc32CvV.lean')).read(), 'GreenCrc32CvJV.lean')
assert v.startswith('/-\n')
v = '/-\n' + PROV % ('0c', 'HE4', 'GreenCrc32CvV', 'vrunCVJ', 'vrunCV', 'on u6, u4, u3, u0 and the claim, passed at every call',
                     '') + v[3:]
v = edit(v, 'vrunCV FatCvj_subst', 'vrunCVJ FatCvj_subst', 11)
for nm in ['u6', 'u4', 'u3', 'u0']:
    v = binder(v, nm)
v = calls(v, 'u6 b t Lb fb ft R', 1)
v = calls(v, 'u4 b t Lb fb ft R', 1)
v = calls(v, 'u3 b t Lb fb ft R', 1)
v = edit(v, 'u0 b g Lb fb fg _ htab', 'u0 b g Lb fb fg _ hbyte htab')
v = claim(v, 'crc32_cvj_value')
v = edit(v, "    TCVv b t Lb fb ft R 4 c l rv ca la o := by\n",
         "    TCVv b t Lb fb ft R 4 c l rv ca la o := by\n  -- row 750: block 4 reads buf[o + 0] … buf[o + 7]\n" + facts('  ', TRIP_O))
a = ("    intro ca la o j hk hoj hinv hI\n    unfold TCVv; refine goCvj 6 rfl rfl rfl ?_; vrunCVJ FatCvj_subst\n"
     "    refine goCvj 7")
v = edit(v, a, "    intro ca la o j hk hoj hinv hI\n    -- row 750: block 7 reads buf[o + 0]\n" + facts('    ', ONE_O)
         + a[len("    intro ca la o j hk hoj hinv hI\n"):])
bt = budget_text('u4')
if bt:
    v = edit(v, "/-- ONE trip of the unrolled `while (len >= 8)` (block 4)", bt + "/-- ONE trip of the unrolled `while (len >= 8)` (block 4)")
v = edit(v, "/-- CW2: when the table's region holds", "/-- " + HARD % 'HE4' + "CW2: when the table's region holds")
assert 'vrunCV ' not in v
open(os.path.join(out_dir, 'GreenCrc32CvJV.lean'), 'x').write(v)
print('value: hbyte', v.count('hbyte'), ' vrunCVJ', v.count('vrunCVJ'), ' facts', v.count(' ≤ 255 := hbyte'))
for bud, reading, d in budgets:
    assert d in ('v4body', 'u4'), ('a budget this tool does not place', d)
