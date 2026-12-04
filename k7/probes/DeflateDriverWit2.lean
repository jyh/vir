/- Row 692 (O95, k7): `deflate_driver` READ BEYOND k = 0, lifting k7/probes/RouterWit3.lean's limit (read at k = 0, no driver
   call). Same block and premises: the empty stored block (bytes 1 0 0 255 255), outmax 0, base 0. Its conclusion is a
   statement over every k-step iteration; here it is read at DEFLATE's own WHOLE run on that block: the correctness theorem
   (`VIRDeflate.Step.correct`) with DEFLATE's run accepting the block (`bS_spec`) gives a k-step iteration to DONE, chosen,
   never typed, and k > 0 is proved (`cD_pos`, from `mode0`), so every one of the k driver calls finishes.
   `bS`, `bS_bytes` and `wDD` are copied VERBATIM from k7/probes/RouterWit3.lean, `bS_spec` from l5/probes/L5Wit3.lean and
   `mode0` from k5/probes/DeflateRunWit.lean, by script at fda156b. LIMIT: one block; k is not displayed. -/
import K7.DeflateDriver
import VIRDeflate.Dynamic

namespace K7
namespace W692
open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5

/-- One final STORED block of length 0. -/
def bS : Array Nat := #[1, 0, 0, 255, 255]

theorem bS_bytes : ∀ x ∈ bS, x < 256 := by
  intro x hx
  simp [bS] at hx
  omega

/-- **deflate_driver, closed:** at bS, its five premises decided; read at k = 0 from the initial store. -/
def wDD := deflate_driver (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide)
  (by decide) 0 _ rfl

theorem bS_spec : VIRDeflate.run false bS 0 = .ok #[] := by
  have h : (VIRDeflate.run false bS 0).toOption = some #[] := by decide +kernel
  generalize VIRDeflate.run false bS 0 = r at h ⊢
  cases r <;> simp_all [Except.toOption]

/-- The initial store is not at DONE: its mode cell is `initCell … 0`. -/
theorem mode0 : modeOf 0 (initStore bS 0 false 0) ≠ mDONE := by
  have h := (initStore_world bS 0 false 0).cell 0 (le_refl 0) (by decide)
  have h' : (initStore bS 0 false 0).H.lookup 0 = some (initCell bS 0 false 0) := by simpa using h
  rw [modeOf, h']
  decide

/-- A k-step iteration of DEFLATE on bS from its initial store to DONE. -/
theorem runDone : ∃ c : Nat × Store, iterS 0 c.1 (initStore bS 0 false 0) = some c.2 ∧ modeOf 0 c.2 = mDONE := by
  obtain ⟨k, σ', hit, hmode, -⟩ := ((VIRDeflate.Step.correct bS 0 false 0 bS_bytes).1 #[]).2 bS_spec
  exact ⟨(k, σ'), hit, hmode⟩

noncomputable def cD := runDone.choose

/-- That iteration takes at least one step: the initial store is not at DONE. -/
theorem cD_pos : 0 < cD.1 := by
  obtain ⟨hit, hmode⟩ := runDone.choose_spec
  show 0 < runDone.choose.1
  generalize runDone.choose = c at hit hmode ⊢
  obtain ⟨k, σ'⟩ := c
  cases k with
  | zero =>
    simp only [iterS, Option.some.injEq] at hit
    subst hit
    exact absurd hmode mode0
  | succ k => exact Nat.succ_pos k

/-- **deflate_driver at DEFLATE's whole run on bS:** every one of its k driver calls finishes. -/
def wDDk := deflate_driver (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide)
  (by decide) cD.1 cD.2 runDone.choose_spec.1

end W692
end K7

#print axioms K7.W692.wDD
#print axioms K7.W692.runDone
#print axioms K7.W692.cD_pos
#print axioms K7.W692.wDDk
