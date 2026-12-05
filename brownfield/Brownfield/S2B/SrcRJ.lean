/-
  STATUS-vir row 734 stage 3 (PREDICTIONS-HARDENED-ZV-2 ADDENDUM 1): `SrcInRange` through T's `--poison-join` statement
  `letE (ite c (ret 0) (letE (ret k) (load [var 0, −1]; ret 0))) rest`, the first `letE` in these proofs whose head is not a
  `ret`. Generic; names no program.
  - `srcR_letE`: a `letE` is in range when its head's own run is, and the continuation is at every value the head returns, on the
    store it returns with (`steps₂_letE`);
  - `load_neg`, `opStep_load_neg`: a load at a negative offset has no value (`Store.load` requires 0 ≤ i);
  - `pj_head_ret`: the poison head returns only `0`, on the store it started with: its else arm stops at the load.
  No cell value is assumed: the test's operands are Ints but its results are Bools, which `Atom.InR₂` does not constrain.
-/
import Brownfield.S2B.SrcRS

namespace Brownfield.SR
open VIRC VIRL1 VIRL2 Brownfield

theorem srcR_letE {τ : Ty₂} {e₁ e₂ : Tm₂} {σ : Store} (h₁ : SrcInRange (e₁, σ))
    (h₂ : ∀ a v σ', Steps₂ (e₁, σ) (.ret a, σ') → Atom.eval a = some v → SrcInRange (e₂.subst 0 v, σ')) :
    SrcInRange (.letE τ e₁ e₂, σ) := by
  intro S hS
  rcases steps₂_letE hS with ⟨e₁', σ', hs, rfl⟩ | ⟨a, v, σ', hs, hv, hs'⟩
  · exact h₁ (e₁', σ') hs
  · exact h₂ a v σ' hs hv S hs'

theorem load_neg {p i : Int} {σ : Store} (hi : i < 0) : Store.load p i σ = none := by
  unfold Store.load
  split
  · rw [if_neg (by omega)]
  · rfl

theorem opStep_load_neg {x : Atom₂} {i : Int} {σ : Store} {r : Atom₂ × Store} (hi : i < 0)
    (h : opStep .load [x, .const (.int i)] σ = some r) : False := by
  unfold opStep at h
  split at h <;> simp_all [load_neg]

/-- Evaluating `[a, const i]` gives `[x, const i]` for some x. -/
theorem evalL_two_const {a : Atom₂} {i : Int} {vs : List Atom₂}
    (h : Atom.evalL [a, .const (.int i)] = some vs) : ∃ x, vs = [x, .const (.int i)] := by
  simp only [Atom.evalL] at h
  cases ha : Atom.eval a with
  | none => simp [ha] at h
  | some x =>
    simp [ha, Atom.eval] at h
    subst h
    exact ⟨x, rfl⟩

/-- **pj_head_ret.** T's `--poison-join` head returns only `0`, on the store it started with. -/
theorem pj_head_ret {τ τ' : Ty₂} {c k a : Atom₂} {σ σ' : Store}
    (h : Steps₂ (.ite c (.ret (.const (.int 0)))
      (.letE τ (.ret k) (.letOp .load [.var 0, .const (.int (-1))] τ' (.ret (.const (.int 0))))), σ) (.ret a, σ')) :
    a = .const (.int 0) ∧ σ' = σ := by
  cases h with
  | step h₁ h₂ =>
    cases h₁ with
    | pure hp =>
      cases hp with
      | iteT _ _ =>
        cases h₂ with
        | refl => exact ⟨rfl, rfl⟩
        | step h₃ _ => exact absurd h₃ no_step_ret
      | iteF _ _ =>
        cases h₂ with
        | step h₃ h₄ =>
          rcases step₂_letE_inv h₃ with ⟨e₁', σ'', hs, -⟩ | ⟨a', v, he, hv, hc⟩
          · exact absurd hs no_step_ret
          · cases hc
            simp only [Tm.subst, Atom.substL, Atom.subst] at h₄
            cases h₄ with
            | step h₅ _ =>
              cases h₅ with
              | pure hp' => cases hp'
              | op hvs hop =>
                obtain ⟨x, rfl⟩ := evalL_two_const hvs
                exact (opStep_load_neg (by omega) hop).elim

end Brownfield.SR

#print axioms Brownfield.SR.srcR_letE
#print axioms Brownfield.SR.pj_head_ret
