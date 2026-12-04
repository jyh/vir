/- Row 689 (O95, k5): `deflate_refines_noovf` READ AT A RUN, lifting k5/probes/DeflateNoOvfWit.lean's limit (its conclusion, a
   statement over source runs, was not read at one). Same block, same premises: the empty stored block (bytes 1 0 0 255 255),
   outmax 0, base 0, k = 0. The run is DEFLATE's own first step from the initial store: the library's correctness theorem
   (`VIRDeflate.Step.correct`) at that block, with DEFLATE's run accepting it (row 684's `bS_spec`, decided by the kernel),
   gives an iteration to DONE; the initial store is not at DONE (`mode0`, decided), so the iteration takes a first step, and
   `K5.stepS_steps` makes that step the ⟶₂ run the conclusion quantifies over. The run is chosen (`Classical.choose`), never
   typed: `wDR1` is `wDR` applied to it.
   `bS`, `bS_bytes` and `wDR` are copied VERBATIM from k5/probes/DeflateNoOvfWit.lean, `bS_spec` from l5/probes/L5Wit3.lean,
   by script. LIMIT: the first step only, read through the correctness theorem; the run's final store is not displayed. -/
import K5.DeflateLoaded
import VIRDeflate.Dynamic

namespace K5.W689
open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5

/-- One final STORED block of length 0. -/
def bS : Array Nat := #[1, 0, 0, 255, 255]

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

end K5.W689

#print axioms K5.W689.wDR
#print axioms K5.W689.run0
#print axioms K5.W689.wDR1
