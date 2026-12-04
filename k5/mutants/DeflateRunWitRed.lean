/- Row 689 (O95, k5): the RED for k5/probes/DeflateRunWit.lean, generated from it by exact replacements.
   ONE change: the block's last byte is 254, not 255, so its LEN/NLEN check fails and DEFLATE's run no longer accepts
   it with empty output: `bS_spec` is decided false. The run is reached THROUGH that answer, so `run0` and `wDR1` carry
   sorryAx; `wDR` (the k = 0 premises, true of any block of bytes) and `mode0` stay green. LIMIT: this reds the route to
   the run, not the existence of a first step (a rejected block also takes one). -/
import K5.DeflateLoaded
import VIRDeflate.Dynamic

namespace K5.W689R
open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5

/-- One final STORED block of length 0. -/
def bS : Array Nat := #[1, 0, 0, 255, 254]

theorem bS_bytes : ∀ x ∈ bS, x < 256 := by
  intro x hx
  simp [bS] at hx
  omega

/-- **deflate_refines_noovf, closed:** at bS, k = 0, every premise proved. -/
def wDR := deflate_refines_noovf (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) 0 _ rfl
  (deflate_noovf_loaded (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide) (by decide)
    0 _ rfl).1
  (deflate_noovf_loaded (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide) (by decide)
    0 _ rfl).2.1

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

/-- A ⟶₂ run of DEFLATE's step term from the initial store that returns, with the returned atom evaluating. -/
theorem run0 : ∃ c : Atom₂ × Store × Atom₂,
    Steps₂ (closeAt 0 stepT, initStore bS 0 false 0) (.ret c.1, c.2.1) ∧ Atom.eval c.1 = some c.2.2 := by
  obtain ⟨k, σ', hit, hmode, -⟩ := ((VIRDeflate.Step.correct bS 0 false 0 bS_bytes).1 #[]).2 bS_spec
  cases k with
  | zero =>
    simp only [iterS, Option.some.injEq] at hit
    subst hit
    exact absurd hmode mode0
  | succ k =>
    simp only [iterS] at hit
    cases h1 : stepS 0 (initStore bS 0 false 0) with
    | none => rw [h1] at hit; simp at hit
    | some σ1 =>
      obtain ⟨q, hs⟩ := K5.stepS_steps h1
      exact ⟨(.const (.cap q), σ1, .const (.cap q)), hs, rfl⟩

noncomputable def cR := run0.choose

/-- **deflate_refines_noovf, read at a run:** `wDR` applied to DEFLATE's first step from the initial store. -/
def wDR1 := wDR cR.1 cR.2.1 cR.2.2 run0.choose_spec.1 run0.choose_spec.2

end K5.W689R

#print axioms K5.W689R.wDR
#print axioms K5.W689R.run0
#print axioms K5.W689R.wDR1
