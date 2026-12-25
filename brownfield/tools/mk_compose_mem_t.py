#!/usr/bin/env python3
"""mk_compose_mem_t.py — STATUS-vir row 800 (PREDICTIONS-COMPOSE-MEM-T): write Brownfield/S2B/ComposeMemT.lean, the generic
memory-carrying x86 composition on the THIN B chain (namespace VIRC.B, the chain G imports).

Carried by text, never retyped, each edit asserted to occur exactly the stated number of times and printed:
- from s3/S3/SrcR.lean: `s2_run_R` and `compile_refines_mem_R` (from the `s2_run_R` docstring up to the `drv_iter_R` block's
  `set_option` line), into namespace VIRC.B. Edits: `HasType₂` → `HasTypeB` (the thin chain's typing); `stepIR_R
  (noAF_of_srel h) h1` → the qualified `S3.stepIR_R (S3.B.noAF_of_srel h) h1` (S3's IR lemma; the thin SRel's NoAF lemma).
  Every other name resolves innermost-first to the thin chain's twin where one exists (s2_init, sim2_step, SRel, EnvRel, VRel)
  and to VIRC's shared original otherwise (stepW_done_mem, stepIR_done_store, match_ret, sim_n, TRel.inst).
- from Brownfield/S2B/X86Gen.lean: G (from its docstring to `end S3.B.G`), renamed `compile_x86_mem`, calling
  `compile_refines_mem_noovf`, its conclusion's done branch extended by `Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R`.
Written by hand (printed in full by this script's output): `compile_refines_mem_noovf`, `compile_refines_mem_R` without its
overflow branch under SrcInRange, by the thin chain's `compile_noovf`.
usage: python3 -I tools/mk_compose_mem_t.py BROWNFIELD_DIR OUT   (OUT opened 'x')"""
import os
import sys

bf, out = sys.argv[1], sys.argv[2]
srcr = open(os.path.join(bf, '..', 's3', 'S3', 'SrcR.lean'), encoding='utf-8').read()
gen = open(os.path.join(bf, 'Brownfield', 'S2B', 'X86Gen.lean'), encoding='utf-8').read()


def cut(t, start, end):
    a = t.index(start)
    b = t.index(end, a)
    return t[a:b]


def edit(t, old, new, n=1):
    k = t.count(old)
    assert k == n, 'edit anchor occurs %d times (want %d): %r' % (k, n, old[:90])
    print('  edit x%d: %r -> %r' % (n, old[:70], new[:70]))
    return t.replace(old, new)


print('from s3/S3/SrcR.lean:')
part1 = cut(srcr, '/-- **s2_run_R.**', 'set_option maxHeartbeats 1000000 in\nopen VIRL1 VIRL2 in\n/-- **drv_iter_R.**')
part1 = edit(part1, 'HasType₂', 'HasTypeB')
part1 = edit(part1, 'stepIR_R (noAF_of_srel h) h1', 'S3.stepIR_R (S3.B.noAF_of_srel h) h1')
part1 = edit(part1, '/-- **s2_run_R.** `s2_run`', '/-- **s2_run_R.** (S3.s2_run_R, carried) the thin chain\'s `s2_run`')
part1 = edit(part1, '/-- **compile_refines_mem_R.** `compile_refines_mem`',
             '/-- **compile_refines_mem_R.** (S3.compile_refines_mem_R, carried, under TypingB) `compile_refines_mem`')

HAND = '''/-- **compile_refines_mem_noovf.** `compile_refines_mem_R` without its overflow branch, under `SrcInRange`: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a VRel-related result AND the final store's
    layout, its memory relation to the word memory, and the start store's regions. -/
theorem compile_refines_mem_noovf {lay σ m} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂) (vs : List Atom₂)
    (ρw₀ : List W) (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true)
    (hok : Tm.ok2 e = true) (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    (hsrc : SrcInRange (instL 0 vs e, σ)) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) (.done ws, m') ∧
        VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧ Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R := by
  intro a σ' w hs hw'
  rcases compile_refines_mem_R Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm a σ' w hs hw' with h | ⟨k, W', hW, hov⟩
  · exact h
  · exact absurd hov (compile_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc k W' hW)

'''
print('hand-written (VIRC.B):')
print(HAND)

print('from Brownfield/S2B/X86Gen.lean:')
part2 = cut(gen, '/-- **G.**', 'end S3.B.G')
part2 = edit(part2, 'theorem compile_x86_noovf', 'theorem compile_x86_mem')
part2 = edit(part2, 'VIRC.B.compile_refines_noovf', 'VIRC.B.compile_refines_mem_noovf')
part2 = edit(part2, "(∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws) ∨",
             "(∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧\n"
             "        Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R) ∨")
part2 = edit(part2, "obtain ⟨k, ws, m', hrun, hv⟩ :=", "obtain ⟨k, ws, m', hrun, hv, hl', hm', hR'⟩ :=")
part2 = edit(part2, "exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩", "exact ⟨mm, .inl ⟨ws, m', hR, hv, hl', hm', hR'⟩⟩")
part2 = edit(part2, '/-- **G.** compile_x86_proved\'s first conjunct, with no `.ovf` branch:',
             '/-- **G_mem.** G (`compile_x86_noovf`, carried) with the final store\'s layout, memory relation and regions on its done\n'
             '    branch; G\'s binders unchanged. G is compile_x86_proved\'s first conjunct, with no `.ovf` branch:')

HEADER = '''/-
  STATUS-vir row 800 (PREDICTIONS-COMPOSE-MEM-T): G_mem, the generic MEMORY-CARRYING x86 composition on the THIN B chain.
  GENERATED by tools/mk_compose_mem_t.py; do not edit, regenerate.
  - `VIRC.B.s2_run_R`, `VIRC.B.compile_refines_mem_R`: S3's (s3/S3/SrcR.lean) carried by text into the thin chain's namespace,
    under TypingB; the thin SRel's run case carries Layout and MemRel exactly as VIRC's (S2B/Sim2T.lean).
  - `VIRC.B.compile_refines_mem_noovf`: the finish branch alone, under SrcInRange.
  - `S3.B.G.compile_x86_mem`: G (S2B/X86Gen.lean) with the done branch extended. G's value-only conclusion relates the CPU's
    memory to a word memory m' (R3's Rep) that nothing ties to the final store σ'; here MemRel lay σ' m' ties it.
  Names no program.
-/
import Brownfield.S2B.X86Gen
import Brownfield.S2B.NoOvfSrcT
import Brownfield.S3T.Sem3
import VIRC.Driver

namespace VIRC.B
open VIRL1 VIRL2

'''
MID = '''end VIRC.B

namespace S3.B.G
open VIRC VIRL1 VIRL2 X86

'''
TAIL = '''end S3.B.G

#print axioms VIRC.B.s2_run_R
#print axioms VIRC.B.compile_refines_mem_R
#print axioms VIRC.B.compile_refines_mem_noovf
#print axioms S3.B.G.compile_x86_mem
'''
text = HEADER + part1 + HAND + MID + part2 + TAIL
open(out, 'x', encoding='utf-8').write(text)
print('wrote %s: %d lines' % (out, text.count('\n')))
