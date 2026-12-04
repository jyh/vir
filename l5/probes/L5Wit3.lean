/- Row 684 (O95, L5): CLOSED witnesses for three L5 roots that `chain_close.py` found applied nowhere (`safety₅`, `correct₅`,
   `ce_step`; harness/HEADLINE-APPS-2026-12-03.md ADDENDUM 2).
   - correct₅ at two inputs, one per side: the empty stored block (bytes 1 0 0 255 255), which DEFLATE's run ACCEPTS with
     empty output, so the ⟶₅ iteration reaches DONE with that output; and the empty input, which DEFLATE's run REJECTS, so
     the ⟶₅ iteration reaches REJECT.
   - safety₅ at the stored block: within DEFLATE's own bound the iteration stops at DONE or REJECT.
   - ce_step at L2's M1 and its first decided step, both directions: ⟶₂'s step gives the ⟶₅ step of the embedding (←),
     and that ⟶₅ step gives an L2 step back (→).
   Every premise is proved; nothing is carried as a hypothesis. -/
import VIRL5

namespace VIRL5.W684
open VIRL1 VIRL2 VIRL5 VIRDeflate.Step

/-- One final STORED block of length 0: BFINAL 1, BTYPE 00, then LEN = 0 and NLEN = 0xFFFF. -/
def bS : Array Nat := #[1, 0, 0, 255, 255]

theorem bS_bytes : ∀ x ∈ bS, x < 256 := by
  intro x hx
  simp [bS] at hx
  omega

/-- DEFLATE's run ACCEPTS bS with empty output (outmax 0), decided by the kernel. -/
theorem bS_spec : VIRDeflate.run false bS 0 = .ok #[] := by
  have h : (VIRDeflate.run false bS 0).toOption = some #[] := by decide +kernel
  generalize VIRDeflate.run false bS 0 = r at h ⊢
  cases r <;> simp_all [Except.toOption]

/-- DEFLATE's run REJECTS the empty input. -/
theorem nil_spec : ∃ r, VIRDeflate.run false #[] 0 = .error r := ⟨_, rfl⟩

/-- **correct₅ at bS, the DONE side:** the ⟶₅ iteration from bS's initial store reaches DONE, and its output is DEFLATE's. -/
theorem w_correct₅_done : ∃ k σ', iterS₅ 0 k (initStore bS 0 false 0) = some σ' ∧ modeOf 0 σ' = mDONE ∧
    outOf 0 bS.size σ' = #[] :=
  ((correct₅ bS 0 false 0 bS_bytes).1 #[]).2 bS_spec

/-- **correct₅ at the empty input, the REJECT side.** -/
theorem w_correct₅_reject : ∃ k σ', iterS₅ 0 k (initStore #[] 0 false 0) = some σ' ∧ modeOf 0 σ' = mREJECT :=
  (correct₅ #[] 0 false 0 (by simp)).2.2 nil_spec

/-- **safety₅ at bS:** within DEFLATE's own bound N, the ⟶₅ iteration stops at DONE or REJECT. -/
theorem w_safety₅ : ∃ N : Nat → Nat → Nat, ∃ k σ', k ≤ N bS.size 0 ∧ iterS₅ 0 k (initStore bS 0 false 0) = some σ' ∧
    (modeOf 0 σ' = mDONE ∨ modeOf 0 σ' = mREJECT) := by
  obtain ⟨N, hN⟩ := safety₅
  exact ⟨N, hN bS 0 false 0 bS_bytes⟩

/-! ## ce_step at L2's M1 and its first decided step. -/

/-- M1's first step, decided by `stepFn₂` from the empty store. -/
def c1 : VIRL2.Config := (VIRL2.stepFn₂ VIRL2.M1 (Store.empty ⊎ Store.empty)).getD (VIRL2.M1, Store.empty)

set_option maxRecDepth 100000 in
theorem M1_step1 : VIRL2.stepFn₂ VIRL2.M1 (Store.empty ⊎ Store.empty) = some c1 := rfl

/-- **ce_step, both directions, at M1's first step:** the L2 step gives the ⟶₅ step of the embedding, and that ⟶₅ step gives
    back an L2 step to a configuration whose embedding is the target. -/
theorem w_ce_step : Step₅ (ιE VIRL2.M1, Store.empty ⊎ Store.empty) (ιE c1.1, c1.2) ∧
    ∃ e' σ', VIRL2.Step₂ (VIRL2.M1, Store.empty ⊎ Store.empty) (e', σ') ∧ (ιE c1.1, c1.2) = (ιE e', σ') := by
  have h5 : Step₅ (ιE VIRL2.M1, Store.empty ⊎ Store.empty) (ιE c1.1, c1.2) :=
    (ce_step VIRL2.M1 _ _).2 ⟨c1.1, c1.2, VIRL2.stepFn₂_sound M1_step1, rfl⟩
  exact ⟨h5, (ce_step VIRL2.M1 _ _).1 h5⟩

end VIRL5.W684

#print axioms VIRL5.W684.w_correct₅_done
#print axioms VIRL5.W684.w_correct₅_reject
#print axioms VIRL5.W684.w_safety₅
#print axioms VIRL5.W684.w_ce_step
