#!/usr/bin/env python3
"""mk_two_pass_image.py — row 1143 (PREDICTIONS-CARES-ONE-IMAGE): the two passes of c-ares 1.11.0 as runs of ONE program that holds two codes.

  TwoPassImage.lean      seven lemmas CUT from Brownfield/StepsMop.lean (3) and Brownfield/WrapWit.lean (4), unchanged; `imgU` and `imgC` (the
                         count's code list, then one writer's); the containments; `atI` (TwoPass.lean's `atW` with the program as an argument);
                         `two_pass_image_u` and `two_pass_image_c`: each is `two_pass_frame`'s statement, CUT from Brownfield/S2B/TwoPassFrame.lean,
                         with ONE writer's clause and with the image in the place of the count's program and of that writer's;
                         `imgU_at`, `imgC_at`; two closed calls on `cpu2`, CUT from `two_pass_frame_closed` and changed the same way.
  TwoPassImageReds.lean  two mutants, one namespace each: R1 `count_not_at` with the bound 2^31 where it has 2^30 (the proof is the module's);
                         R2 `runP_sub` used for ONE MORE step than the part's run is known not to have stopped.
Every anchor is asserted to occur the stated number of times and printed. The tool has no compare mode: the files' custody is their build logs.

usage: python3 -I tools/mk_two_pass_image.py BROWNFIELD_DIR OUTDIR   (OUTDIR must exist; each of the two files is opened 'x')"""
import os
import re
import sys

bf, outdir = sys.argv[1:3]


def read(*p):
    return open(os.path.join(bf, *p), encoding='utf-8').read()


def edit(t, old, new_, n=1):
    assert t.count(old) == n, 'anchor occurs %d times, not %d: %r' % (t.count(old), n, old[:90])
    print('  edit x%d: %r -> %r' % (n, old[:60], new_[:60]))
    return t.replace(old, new_)


def cut(src, a, b):
    """The text of src from its one occurrence of a up to (not with) the next occurrence of b."""
    assert src.count(a) == 1, (a, src.count(a))
    i = src.index(a)
    return src[i:src.index(b, i)]


def split1(t, sep):
    assert t.count(sep) == 1, 'separator occurs %d times, not 1: %r' % (t.count(sep), sep)
    return t.split(sep)


def put(name, text):
    assert '\t' not in text
    open(os.path.join(outdir, name), 'x', encoding='utf-8').write(text)
    print('  wrote %s: %d lines' % (name, text.count('\n')))


# ---------------------------------------------------------------- 1. the seven lemmas, cut unchanged
print('the seven lemmas')
sm = read('Brownfield', 'StepsMop.lean')
ww = read('Brownfield', 'WrapWit.lean')
copies = [
    cut(sm, 'theorem halt_stop ', '\n\n'),
    cut(sm, 'theorem runP_stuck ', '\n\n'),
    cut(sm, '/-- A run in a part of a program is a run of the program, as long as it has not stopped. -/\ntheorem runP_sub ', '\n\n'),
    cut(ww, 'theorem map_or_some ', '\n\n'),
    cut(ww, 'theorem find?_app_none ', '\n\n'),
    cut(ww, 'theorem at?_app_left ', '\n\n'),
    cut(ww, 'theorem at?_app_right ', '\n\n'),
]
for c in copies:
    print('  cut: %d lines, %r' % (c.count('\n') + 1, c.split(' ', 2)[1] if c.startswith('theorem') else 'runP_sub (with its docstring)'))
COPIES = '\n\n'.join(copies)
assert COPIES.count('theorem ') == 7 and 'sorry' not in COPIES

# ---------------------------------------------------------------- 2. the statements, cut from TwoPassFrame.lean
print('two_pass_frame')
tf = read('Brownfield', 'S2B', 'TwoPassFrame.lean')
two = cut(tf, 'theorem two_pass_frame {ilen', ' := by\n')
prem, concl = split1(two, ' :\n    ∃ n1, ')
head, rest = split1('∃ n1, ' + concl, '\n      (∃ n2, ')
Uc, Cc = split1(rest, ') ∧\n      ∃ n2, ')
assert head.endswith(' ∧') and 'n2' not in head


def image_stmt(name, img, writer, clause, n_writer):
    p = edit(prem, 'theorem two_pass_frame {ilen', 'theorem %s {ilen' % name)
    h = edit(head, 'X86.runP (PKr ilen) n1 s', 'X86.runP (%s ilen) n1 s' % img, 3)
    c = edit(clause, 'X86.runP (%s ilen) n2 (atW ilen ' % writer, 'X86.runP (%s ilen) n2 (atI (%s ilen) ' % (img, img), n_writer)
    t = p + ' :\n    ' + h + '\n      ∃ n2, ' + c
    for w in ('PKr', 'PRu', 'S2BRanE.PR', 'atW'):
        assert w not in t, w
    assert t.count('X86.runP (%s ilen)' % img) == 3 + n_writer
    return t


stmt_u = image_stmt('two_pass_image_u', 'imgU', 'PRu', Uc, 8)
stmt_c = image_stmt('two_pass_image_c', 'imgC', 'S2BRanE.PR', Cc, 5)
CALL = 'two_pass_frame hlen nm r h0 hr hl2 hon M hM hM2 hret0 hret1 h'
assert prem.count('(hlen :') == 1 and prem.endswith('(h : CalledK (nm ++ 0 :: r) ret0 s)')
explicit =' '.join(re.findall(r'\(([A-Za-z0-9 ]+) : ', prem))   # the explicit binders of `two_pass_frame`, in order
assert CALL == 'two_pass_frame ' + explicit, (CALL, explicit)
print('  the explicit binders of two_pass_frame, in order: %s' % explicit)
ATW = 'atW ilen (nm ++ 0 :: r).length ret1 n1 s'


def image_proof(img, writer, pat, hyps, n):
    return ('''  obtain ⟨n1, a1, a2, %s⟩ := %s
  have e1 : X86.runP (%s ilen) n1 s = X86.runP (PKr ilen) n1 s := runP_sub (count_in_%s ilen) n1 s a1.1
  have e2 : X86.runP (%s ilen) %s (%s) = X86.runP (%s ilen) %s (%s) :=
    runP_sub (writer_in_%s fun o => (hlen o).2) %s _ %s.1
  have eW : %s = atI (%s ilen) (nm ++ 0 :: r).length ret1 n1 s := by
    unfold atW atI
    rw [e1]
  rw [← e1] at a1 a2
  rw [← e2, eW] at %s
  exact ⟨n1, a1, a2, %s, %s⟩''' % (pat, CALL, img, img, img, n, ATW, writer, n, ATW, img, n, hyps[0], ATW, img, ' '.join(hyps), n, ', '.join(hyps)))


proof_u = image_proof('imgU', 'PRu', '⟨n2, b1, b2, b3, b4, b5, b6⟩, -', ['b1', 'b2', 'b3', 'b4', 'b5', 'b6'], 'n2')
proof_c = image_proof('imgC', 'S2BRanE.PR', '-, n3, c1, c2, c3', ['c1', 'c2', 'c3'], 'n3')

print('two_pass_frame_closed')
cl = cut(tf, 'theorem two_pass_frame_closed : ', ' := by\n')
cpre, crest = split1(cl, ' ∧\n    ∃ n1, ')
chead, crest2 = split1('∃ n1, ' + crest, '\n      (∃ n2, ')
cU, cC = split1(crest2, ') ∧\n      ∃ n2, ')
IL = 'S2BRan.S4.ilen'


def closed_stmt(name, img, writer, clause, n_writer):
    p = edit(cpre, 'theorem two_pass_frame_closed : ', 'theorem %s : ' % name)
    h = edit(chead, 'X86.runP (PKr %s) n1 cpu2' % IL, 'X86.runP (%s %s) n1 cpu2' % (img, IL), 3)
    c = edit(clause, 'X86.runP (%s %s) n2 (atW %s ' % (writer, IL, IL), 'X86.runP (%s %s) n2 (atI (%s %s) ' % (img, IL, img, IL), n_writer)
    t = p + ' ∧\n    ' + h + '\n      ∃ n2, ' + c
    for w in ('PKr', 'PRu', 'S2BRanE.PR', 'atW'):
        assert w not in t, w
    return t


cstmt_u = closed_stmt('two_pass_image_u_closed', 'imgU', 'PRu', cU, 6)
cstmt_c = closed_stmt('two_pass_image_c_closed', 'imgC', 'S2BRanE.PR', cC, 4)
ARGS = IL + '_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot 1 (by decide) (by decide) (ret0 := 0x500000) (ret1 := 0x500008) (by decide) (by decide) called2'
assert tf.count('two_pass_frame ' + ARGS) == 1
P2 = '  have p2 : cpu2.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 2)) 8 = 0xA5A5A5A5A5A5A5A5 := by decide +kernel\n'
P3 = '  have p3 : cpu2.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 3)) 8 = 0xA5A5A5A5A5A5A5A5 := by decide +kernel\n'
assert tf.count(P2) == 2 and tf.count(P3) == 2   # the two closed calls of TwoPassFrame.lean each have both
cproof_u = ('  obtain ⟨n1, a1, a2, n2, b1, b2, b3, -, b5, b6⟩ :=\n    two_pass_image_u ' + ARGS + '\n  rw [cnt_dot] at a2 b3 b5 b6\n' + P2 + P3 +
            '  exact ⟨⟨by decide +kernel, by decide +kernel, p2, p3⟩, n1, a1, a2, n2, ⟨b1.1, b1.2.1⟩, b2, b3, b5, (b6 3 (by decide) (by decide)).trans p3⟩')
cproof_c = ('  obtain ⟨n1, a1, a2, n3, c1, c2, c3⟩ :=\n    two_pass_image_c ' + ARGS + '\n  rw [cnt_dot] at a2 c3\n' + P2 + P3 +
            '  refine ⟨⟨by decide +kernel, by decide +kernel, p2, p3⟩, n1, a1, a2, n3, ⟨c1.1, c1.2.1⟩, c2, ?_⟩\n  exact c3.trans p2')

# ---------------------------------------------------------------- 3. the module
OPENS = '''open VIRC (W cellAddr)
open Brownfield.CS (enc)
open Brownfield.CR (endsEscL cntL on_dot cnt_dot)
open Brownfield.S2BRanH (PRu)
open Brownfield.S2BRanK (PKr CalledK)
open Brownfield.S2BTwo (glueC atW cpu2 called2 stub0 PKr_at_base PRu_at_base PR_at_base PKr_at_base_closed PRu_at_base_closed PR_at_base_closed)
open Brownfield.S2BTwoF (two_pass_frame)'''


def count_not_at(bound):
    """`count_not_at` (the module's, bound '2 ^ 30') or R1's mutant of it (another bound): the statement from ` {ilen` on, and the proof."""
    return ('''{ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) {a : W} (ha : a.toNat ≤ 0x200000000000 + %s) : ∀ q ∈ (PKr ilen).code, q.1 ≠ a := by
  rintro ⟨b, i⟩ hq e
  have hb0 : S2BRanK.baseK.toNat = 0x200080000000 := by decide
  have h2 := code_ge (pc := S2BRanK.baseK) (S2BRanK.bytesK_le30 ilen h) (by omega) hq
  have e' : b = a := e
  subst e'
  omega''' % bound)


AX = ['runP_sub', 'at?_app_left', 'at?_app_right', 'code_ge', 'count_not_at', 'count_in_imgU', 'count_in_imgC', 'writer_in_imgU', 'writer_in_imgC',
      'two_pass_image_u', 'two_pass_image_c', 'imgU_at', 'imgC_at', 'two_pass_image_u_closed', 'two_pass_image_c_closed']
mod = ('''/-
  Row 1143 (PREDICTIONS-CARES-ONE-IMAGE): THE TWO PASSES OF `ares_create_query` IN c-ares 1.11.0 (CVE-2016-5180) AS RUNS OF ONE PROGRAM THAT HOLDS TWO CODES, ON THE PREMISES OF `two_pass_frame` (a name on the bug; a table of instruction lengths from 1 to 15).
  `two_pass_frame` (TwoPassFrame.lean) has each run as a run of ITS OWN `X86.Program`: the count's (`PKr`), the writer's without checks (`PRu`), the writer's with checks (`PR`).
  Here `imgU ilen` is ONE program whose code list is the count's and then the writer's without checks, and `imgC ilen` the count's and then the writer's with checks (the two
  writers stand at the same base, so no one program of this shape holds both). `two_pass_image_u` and `two_pass_image_c` are `two_pass_frame`, one writer each, with every run a run of the image.
  GENERATED by tools/mk_two_pass_image.py: the seven lemmas of part 1 are CUT from StepsMop.lean and WrapWit.lean (this file's imports hold neither); the statements of the two
  theorems and of the two closed calls are CUT from TwoPassFrame.lean and changed at the programs; do not edit.
  What it does NOT say: that any instruction performs the caller's moves (between the two runs the image's machine is changed by `glueC`, a function in Lean); that the image is the
  library's (the addresses are this layer's own; c-ares allocates its buffer between the passes); anything of bytes (a program here is a list of (address, instruction) pairs); that an
  image holds NOTHING BUT the two codes (the containments go one way: every instruction of a part is one of the image); one program with all three codes; anything new about what a run
  does (every fact is `two_pass_frame`'s, read on another program).
-/
import Brownfield.S2B.TwoPassFrame
import Brownfield.S2B.TwoPassCodeAt

namespace Brownfield.S2BImg
''' + OPENS + '''

/-! ## 1. Seven lemmas, cut unchanged: three of StepsMop.lean (a run in a part is a run of the whole, while it has not stopped), four of WrapWit.lean (a code list in two parts) -/

section
open X86

''' + COPIES + '''

end

/-! ## 2. The two images and what they hold -/

/-- **The image without checks: the count's code list, then the list of the name writer compiled WITHOUT checks.** -/
def imgU (ilen : X86.Op → Nat) : X86.Program := { code := (PKr ilen).code ++ (PRu ilen).code }

/-- **The image with checks: the count's code list, then the list of the name writer compiled WITH checks.** -/
def imgC (ilen : X86.Op → Nat) : X86.Program := { code := (PKr ilen).code ++ (S2BRanE.PR ilen).code }

/-- Every address of a placed list of at most 2^30 bytes, placed under 2^63, is at or behind the list's start. -/
theorem code_ge {C : S3.Ctx3} {pc : W} {l : List S3.AI} (hb : S3.bytes C l ≤ 2 ^ 30) (hpc : pc.toNat < 2 ^ 63) {a : W} {i : X86.Instr} (hm : (a, i) ∈ S3.asm C pc l) :
    pc.toNat ≤ a.toNat :=
  Brownfield.S2BRanS.asm_at_ge C pc l (by omega) hm

/-- **For a table of lengths of at most 15, no pair of the count's code list stands at an address at or under 0x200000000000 + 2^30** (above which, for such a table, no instruction of a writer starts: their `_range` theorems). -/
theorem count_not_at ''' + count_not_at('2 ^ 30') + '''

/-- Every instruction of the count is one of the image without checks, at the same address. -/
theorem count_in_imgU (ilen : X86.Op → Nat) : ∀ a i, (PKr ilen).at? a = some i → (imgU ilen).at? a = some i :=
  fun _ _ hi => at?_app_left (p := PKr ilen) (l := (PRu ilen).code) hi

/-- Every instruction of the count is one of the image with checks, at the same address. -/
theorem count_in_imgC (ilen : X86.Op → Nat) : ∀ a i, (PKr ilen).at? a = some i → (imgC ilen).at? a = some i :=
  fun _ _ hi => at?_app_left (p := PKr ilen) (l := (S2BRanE.PR ilen).code) hi

/-- **Every instruction of the name writer without checks is one of the image without checks, at the same address**: the count's list is searched first and has no pair there. -/
theorem writer_in_imgU {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PRu ilen).at? a = some i → (imgU ilen).at? a = some i := by
  intro a i hi
  have e : (imgU ilen).at? a = (PRu ilen).at? a :=
    at?_app_right (p := PKr ilen) (l := (PRu ilen).code) (count_not_at h (S2BRanH.PRu_range ilen h hi).2)
  exact e.trans hi

/-- **Every instruction of the name writer with checks is one of the image with checks, at the same address.** -/
theorem writer_in_imgC {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) : ∀ a i, (S2BRanE.PR ilen).at? a = some i → (imgC ilen).at? a = some i := by
  intro a i hi
  have e : (imgC ilen).at? a = (S2BRanE.PR ilen).at? a :=
    at?_app_right (p := PKr ilen) (l := (S2BRanE.PR ilen).code) (count_not_at h (S2BRanE.PR_range ilen h hi).2)
  exact e.trans hi

/-- **Each image has the stub's first instruction at BOTH bases**: at 0x200080000000 (the count's) and at 0x200000000000 (the writer's). -/
theorem imgU_at {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    (imgU ilen).at? 0x200080000000 = some ⟨stub0, S3.blen ilen stub0⟩ ∧ (imgU ilen).at? 0x200000000000 = some ⟨stub0, S3.blen ilen stub0⟩ :=
  ⟨count_in_imgU ilen _ _ (PKr_at_base h), writer_in_imgU (fun o => (h o).2) _ _ (PRu_at_base h)⟩

theorem imgC_at {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    (imgC ilen).at? 0x200080000000 = some ⟨stub0, S3.blen ilen stub0⟩ ∧ (imgC ilen).at? 0x200000000000 = some ⟨stub0, S3.blen ilen stub0⟩ :=
  ⟨count_in_imgC ilen _ _ (PKr_at_base h), writer_in_imgC (fun o => (h o).2) _ _ (PR_at_base h)⟩

-- At s4/'s table of lengths, with the length written 4: each image at both bases.
example : (imgU S2BRan.S4.ilen).at? 0x200080000000 = some ⟨stub0, 4⟩ := count_in_imgU S2BRan.S4.ilen _ _ PKr_at_base_closed
example : (imgU S2BRan.S4.ilen).at? 0x200000000000 = some ⟨stub0, 4⟩ := writer_in_imgU (fun o => (S2BRan.S4.ilen_ok o).2) _ _ PRu_at_base_closed
example : (imgC S2BRan.S4.ilen).at? 0x200080000000 = some ⟨stub0, 4⟩ := count_in_imgC S2BRan.S4.ilen _ _ PKr_at_base_closed
example : (imgC S2BRan.S4.ilen).at? 0x200000000000 = some ⟨stub0, 4⟩ := writer_in_imgC (fun o => (S2BRan.S4.ilen_ok o).2) _ _ PR_at_base_closed

/-! ## 3. The two passes as runs of one image -/

/-- The machine at the writer's call, the count's run being a run of the program p, then the caller's moves: TwoPass.lean's `atW` with the program as an argument. -/
def atI (p : X86.Program) (len : Nat) (ret1 : W) (n : Nat) (s : X86.Cpu) : X86.Cpu := glueC len ret1 (X86.runP p n s)

/-- **`two_pass_image_u`: THE COUNT, THEN THE CALLER'S MOVES, THEN THE NAME WRITER WITHOUT CHECKS, BOTH RUNS AS RUNS OF THE ONE PROGRAM `imgU ilen`.** The premises are `two_pass_frame`'s, unchanged. The conclusion is `two_pass_frame`'s count clauses and its clause of the writer without checks, with `imgU ilen` where it has the count's program and that writer's. Between the two runs the machine is changed by `glueC` (`atI`): no instruction of the image performs the caller's moves. -/
''' + stmt_u + ''' := by
''' + proof_u + '''

/-- **`two_pass_image_c`: THE COUNT, THEN THE CALLER'S MOVES, THEN THE NAME WRITER WITH CHECKS (status FAULT), BOTH RUNS AS RUNS OF THE ONE PROGRAM `imgC ilen`.** The premises are `two_pass_frame`'s, unchanged. The conclusion is its count clauses and its clause of the writer with checks, with `imgC ilen` where it has the count's program and that writer's. -/
''' + stmt_c + ''' := by
''' + proof_c + '''

/-! ## 4. Closed calls on `cpu2` (TwoPass.lean's machine: the name `\\.`, a pattern in the fourth argument cell and in the four cells from the buffer's address) -/

/-- **The two passes on `\\.` as runs of `imgU` at s4/'s lengths.** `two_pass_frame_closed`'s count clauses and its clause of the writer without checks, each run a run of the image. -/
''' + cstmt_u + ''' := by
''' + cproof_u + '''

/-- **The two passes on `\\.` as runs of `imgC` at s4/'s lengths.** `two_pass_frame_closed`'s count clauses and its clause of the writer with checks (status FAULT), each run a run of the image. -/
''' + cstmt_c + ''' := by
''' + cproof_c + '''

end Brownfield.S2BImg

''' + '\n'.join('#print axioms Brownfield.S2BImg.' + n for n in AX) + '\n')
print('TwoPassImage.lean')
assert mod.count('theorem ') == 7 + 12 and mod.count('\ndef ') == 3 and mod.count('\nexample ') == 4
for n in AX:
    assert mod.count('theorem ' + n + ' ') == 1, n
put('TwoPassImage.lean', mod)
ML = mod.split('\n')
print('  #print axioms lines: %d to %d' % (ML.index('#print axioms Brownfield.S2BImg.' + AX[0]) + 1, ML.index('#print axioms Brownfield.S2BImg.' + AX[-1]) + 1))
print('  X86.runP occurs %d times in two_pass_image_u, %d in two_pass_image_c' % (stmt_u.count('X86.runP'), stmt_c.count('X86.runP')))

# ---------------------------------------------------------------- 4. the reds
print('TwoPassImageReds.lean')
red = ('''/-
  REDS of row 1143 (PREDICTIONS-CARES-ONE-IMAGE). GENERATED by tools/mk_two_pass_image.py; do not edit.
  R1: `count_not_at` with the bound 0x200000000000 + 2^31, which IS the count's base, where the module has 2^30; the proof is the module's.
  R2: the image's run is the writer's run for ONE MORE step than the writer's run is known not to have stopped; the proof is `runP_sub` with the premise at n.
-/
import Brownfield.S2B.TwoPassImage

namespace Brownfield.S2BImg
open VIRC (W)
open Brownfield.S2BRanH (PRu)
open Brownfield.S2BRanK (PKr)

namespace R1
-- The MUTANT: no pair of the count's code list stands at an address at or under 0x200000000000 + 2^31.
example ''' + count_not_at('2 ^ 31') + '''
end R1

namespace R2
-- The MUTANT: n + 1 steps of the image are n + 1 steps of the writer, from a run of the writer that has not stopped after n.
example {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (n : Nat) (s : X86.Cpu) (hs : (X86.runP (PRu ilen) n s).stopped = false) :
    X86.runP (imgU ilen) (n + 1) s = X86.runP (PRu ilen) (n + 1) s :=
  runP_sub (writer_in_imgU h) (n + 1) s hs
end R2

end Brownfield.S2BImg
''')
put('TwoPassImageReds.lean', red)
RL = red.split('\n')
s1 = [k + 1 for k, l in enumerate(RL) if l == '  omega']
s2 = [(k + 1, l.index(' hs') + 1) for k, l in enumerate(RL) if l.startswith('  runP_sub (writer_in_imgU h) (n + 1) s hs')]
assert len(s1) == 1 and len(s2) == 1
print('  the sites: R1 at %d:2 (the `omega`), R2 at %d:%d (the argument `hs`)' % (s1[0], s2[0][0], s2[0][1]))
