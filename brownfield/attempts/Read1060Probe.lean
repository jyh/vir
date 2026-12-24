/-
  row 1060: the non-author read of what row 1058 added. Written before its build. Nothing imports this file.
  READ-1058 says that every counted rule that cJSON's stage 3 needs is proved in attempts/Read1058Probe.lean. The two steppers name ten rules, and all ten have a counted twin there. But the dispatcher is a chain with a DEFAULT, which is entered by a rule of its own
  (`enter_defaultR` over `dispatch_defaultR`, S2B/SrcR.lean), and cJSON's block 48, the return, is that default. These two had no twin.
  PREDICTED: both are proved by SrcR.lean's texts, `enter_defaultRN` spending a step as `enterRN` does; and block 48 of cJSON's own term is in range for k + 1 steps at any k, any indices, any flags and any store, by them (`ret48`).
-/
import Brownfield.GreenCjJ
import Brownfield.S2B.StepJ

namespace Brownfield.R1060
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS

/-! ## Read1058Probe's definitions and the rules used here, again (nothing imports that file) -/

inductive Reach : Nat → Config → Config → Prop
  | refl (n : Nat) (c : Config) : Reach n c c
  | step {n : Nat} {c c' c'' : Config} : Step₂ c c' → Reach n c' c'' → Reach (n + 1) c c''

def RN (k : Nat) (c : Config) : Prop := ∀ i, i < k → ∀ S, Reach i c S → Tm.HeadInR S.1

theorem rn_mono {j k : Nat} {c : Config} (h : RN k c) (hjk : j ≤ k) : RN j c := fun i hi => h i (Nat.lt_of_lt_of_le hi hjk)

theorem rn_det1 {k : Nat} {e e' : Tm₂} {σ : Store} (hh : Tm.HeadInR e) (hdet : ∀ c, Step₂ (e, σ) c → c = (e', σ)) (h : RN k (e', σ)) : RN (k + 1) (e, σ) := by
  intro i hi S hS
  cases hS with
  | refl => exact hh
  | step h1 h2 =>
    rw [hdet _ h1] at h2
    exact h _ (by omega) S h2

theorem rn_det {k : Nat} {e e' : Tm₂} {σ : Store} (hh : Tm.HeadInR e) (hdet : ∀ c, Step₂ (e, σ) c → c = (e', σ)) (h : RN k (e', σ)) : RN k (e, σ) :=
  rn_mono (rn_det1 hh hdet h) (Nat.le_succ k)

theorem rn_ret {k : Nat} {a : Atom₂} {σ : Store} (hh : Atom.InR₂ a) : RN k (.ret a, σ) := by
  intro i _ S hS
  cases hS with
  | refl => exact hh
  | step h₁ _ => exact absurd h₁ no_step_ret

theorem rn_ite_false {k : Nat} {a : Atom₂} {e₁ e₂ : Tm₂} {σ : Store} {c : Const} (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (hh : Atom.InR₂ a)
    (h : RN k (e₂, σ)) : RN k (.ite a e₁ e₂, σ) := rn_det hh (det_ite (.iteF ha hb) σ) h

/-! ## The two that were missing -/

theorem dispatch_defaultRN {k : Nat} {F v : Atom₂} {t : Nat} {σ : Store} (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) (hI : Atom.InR₂ (Atom.subst v 0 F)) :
    ∀ (bs : List Code) (m : Nat) (d : Code), t = m + bs.length → RN k (((raiseT d).subst 0 v).subst 0 F, σ) → RN k (((raiseT (chain m bs d)).subst 0 v).subst 0 F, σ) := by
  intro bs
  induction bs with
  | nil => intro m d _ h; exact h
  | cons b₀ bs ih =>
    intro m d ht h
    simp only [List.length_cons] at ht
    show RN k (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int m)]) (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (m + 1) bs d)).subst 0 v).subst 0 F), σ)
    exact rn_ite_false (tag_eval hv m) (by simp [S₂, Const.toBool]; omega) (tagInR hv hI m) (ih (m + 1) d (by omega) h)

/-- `enter_defaultR`'s twin: it spends a step, as `enterRN` does. -/
theorem enter_defaultRN {k : Nat} {D d : Code} {bs : List Code} {a v : Atom₂} {σ : Store} (t : Nat) (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t))) (ht : t = bs.length)
    (hI : Atom.InR₂ (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) (hA : Atom.InR₂ a)
    (h : RN k (((raiseT d).subst 0 v).subst 0 (.fix tunit tunit (raiseT D)), σ)) : RN (k + 1) (.app (.fix tunit tunit (raiseT D)) a, σ) := by
  have h' := dispatch_defaultRN (σ := σ) hv hI bs 0 d (by omega) h
  rw [← hD] at h'
  exact rn_det1 (appInR hA) (det_app (.appFix rfl ha) σ) h'

/-! ## On cJSON's own return block -/

open Brownfield.CJV

theorem ret48 (k : Nat) (w j p : Int) (b1 b2 b3 b4 : Bool) (σ : Store) : RN (k + 1) (.app FatC (sC 48 w j p b1 b2 b3 b4), σ) := by
  have h : RN k (((raiseT dRetC).subst 0 (sC 48 w j p b1 b2 b3 b4)).subst 0 FatC, σ) := rn_ret (inR_of_noPrim rfl)
  rw [← cj_default] at h
  exact enter_defaultRN 48 cj_chain rfl rfl rfl (inR_of_noPrim rfl) (inR_of_noPrim rfl) h

end Brownfield.R1060

#print axioms Brownfield.R1060.enter_defaultRN
#print axioms Brownfield.R1060.ret48
