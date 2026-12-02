/-
  STATUS-vir row 585 stage 3 (PREDICTIONS-STRLCPY-SRC SR1): GENERIC R-STEP rules that crc32_z never needed, for a program that
  STORES and branches on LOADED data. Each memory rule fixes the region map R (a store never changes it), so a region length read
  once bounds every later index: a load that steps had 0 ≤ i < R(p) (Store.load's own test). `srcR_ldR` and `srcR_stR` are SrcR's
  `srcR_ld` proof with the op fact KEPT rather than discarded. No program is named here.
-/
import Brownfield.S2B.SrcR

namespace Brownfield.SRS
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR

/-- A load that returns had its index inside its region. -/
theorem load_bound {p i n : Int} {σ : Store} {m : Nat} (h : Store.load p i σ = some n) (hR : σ.R.lookup p = some m) :
    0 ≤ i ∧ i < (m : Int) := by
  unfold Store.load at h
  rw [hR] at h
  dsimp only at h
  split at h
  · assumption
  · cases h

/-- A store keeps the region map. -/
theorem store_R {p i v : Int} {σ σ' : Store} (h : Store.store p i v σ = some σ') : σ'.R = σ.R := by
  unfold Store.store at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- A load, with its continuation proved under its index's region bound, for a fixed region map R. -/
theorem srcR_ldR {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {R : Finmap (fun _ : Int => Nat)} {p j : Int} {m : Nat}
    (hσ : σ.R = R) (hR : R.lookup p = some m)
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hh : Atom.InRL₂ as)
    (h : 0 ≤ j → j < (m : Int) → ∀ n : Int, SrcInRange (e.subst 0 (.const (.int n)), σ)) :
    SrcInRange (.letOp .load as τ e, σ) := by
  intro S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ =>
    cases h₁ with
    | pure h' => cases h'
    | op hvs' hop =>
      rw [hvs] at hvs'; cases hvs'
      simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
      obtain ⟨n, hn, rfl, rfl⟩ := hop
      have hb := load_bound (m := m) hn (by rw [hσ]; exact hR)
      exact h hb.1 hb.2 n S h₂

/-- A store: the continuation runs on the written store, which keeps R; it is proved for every such store. -/
theorem srcR_stR {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {R : Finmap (fun _ : Int => Nat)} {p j v : Int}
    (hσ : σ.R = R) (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j), .const (.int v)]) (hh : Atom.InRL₂ as)
    (h : ∀ σ' : Store, σ'.R = R → SrcInRange (e.subst 0 (.const (.cap p)), σ')) :
    SrcInRange (.letOp .store as τ e, σ) := by
  intro S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ =>
    cases h₁ with
    | pure h' => cases h'
    | op hvs' hop =>
      rw [hvs] at hvs'; cases hvs'
      simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
      obtain ⟨σ', hst, rfl, rfl⟩ := hop
      exact h σ' ((store_R hst).trans hσ) S h₂

/-- A branch on data: both arms in range. -/
theorem srcR_iteB {a : Atom₂} {e₁ e₂ : Tm₂} {σ : Store} (hh : Atom.InR₂ a)
    (h₁ : SrcInRange (e₁, σ)) (h₂ : SrcInRange (e₂, σ)) : SrcInRange (.ite a e₁ e₂, σ) := by
  intro S hS
  cases hS with
  | refl => exact hh
  | step h h' =>
    cases h with
    | pure hp =>
      cases hp with
      | iteT _ _ => exact h₁ S h'
      | iteF _ _ => exact h₂ S h'

/-- The in-block stepper for a program that stores: vstepR's alternatives in order, its load rule preceded by `srcR_ldR` (the
    region facts found by `assumption`; a load whose region has no fact in context falls back to SrcR's `srcR_ld`), plus
    `srcR_stR`, and `srcR_iteB` LAST, after the rules that decide a branch. Every `ite` rule checks a CONSTANT condition by the
    term `inR_of_noPrim rfl` before any `hinr` (bf-263: hinr's simp on a const condition whose Bool payload is
    `decide (signExtend 32 (ofInt 8 n) = 0)`, n a symbolic loaded byte, ran past 200,000 heartbeats). -/
macro "vstepRS" : tactic => `(tactic| first
  | refine srcR_letRet rfl (inR_of_noPrim rfl) ?_
  | refine srcR_letRet rfl (by hinr [Atom.InR₂]) ?_
  | refine srcR_mop rfl rfl (inRL_of_noPrim rfl) ?_
  | refine srcR_mop rfl rfl (by hinr [Atom.InR₂]) ?_
  | (refine srcR_ite_true rfl ?_ (inR_of_noPrim rfl) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_false rfl ?_ (inR_of_noPrim rfl) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_true rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_false rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | refine srcR_ldR (by assumption) (by assumption) rfl (inRL_of_noPrim rfl) (fun _ _ _ => ?_)
  | refine srcR_ldR (by assumption) (by assumption) rfl (by hinr [Atom.InR₂]) (fun _ _ _ => ?_)
  | refine srcR_ld rfl (inRL_of_noPrim rfl) (fun _ => ?_)
  | refine srcR_ld rfl (by hinr [Atom.InR₂]) (fun _ => ?_)
  | refine srcR_stR (by assumption) rfl (inRL_of_noPrim rfl) (fun _ _ => ?_)
  | refine srcR_stR (by assumption) rfl (by hinr [Atom.InR₂]) (fun _ _ => ?_)
  | refine srcR_iteB (inR_of_noPrim rfl) ?_ ?_
  | refine srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_
  | fail "vstepRS: no in-block rule applies")

syntax "vrunRS " ident : tactic
macro_rules
  | `(tactic| vrunRS $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRS; try vnorm $h))))

/-- The stepper for a block that branches on LOADED data: an ite whose condition is a CONSTANT (a `.m (.cmp …)` result on a loaded
    byte, after substitution) is SPLIT by `srcR_iteB` without any attempt to decide it; an ite whose condition is a `.prim` (T's
    movechk guard `o' + 1 == 0`, decidable from context facts) is still DECIDED. The order of the alternatives does it: the
    `srcR_iteB (inR_of_noPrim rfl)` rule comes before the deciding rules, and `inR_of_noPrim rfl` fails on a `.prim`.
    History: bf-262, bf-263 and bf-264 all died at block 3 with a simp past 200,000 heartbeats (a runtime exception `first` does
    not catch). Two single-step diagnoses (the deciding simp; hinr on the condition) each missed. bf-263/264's version of this
    stepper also split block 3's decidable GUARD, walking an infeasible arm. This version decides that guard. -/
macro "vstepRSB" : tactic => `(tactic| first
  | refine srcR_letRet rfl (inR_of_noPrim rfl) ?_
  | refine srcR_letRet rfl (by hinr [Atom.InR₂]) ?_
  | refine srcR_mop rfl rfl (inRL_of_noPrim rfl) ?_
  | refine srcR_mop rfl rfl (by hinr [Atom.InR₂]) ?_
  | refine srcR_iteB (inR_of_noPrim rfl) ?_ ?_
  | (refine srcR_ite_true rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_false rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | refine srcR_ldR (by assumption) (by assumption) rfl (inRL_of_noPrim rfl) (fun _ _ _ => ?_)
  | refine srcR_ldR (by assumption) (by assumption) rfl (by hinr [Atom.InR₂]) (fun _ _ _ => ?_)
  | refine srcR_ld rfl (inRL_of_noPrim rfl) (fun _ => ?_)
  | refine srcR_ld rfl (by hinr [Atom.InR₂]) (fun _ => ?_)
  | refine srcR_stR (by assumption) rfl (inRL_of_noPrim rfl) (fun _ _ => ?_)
  | refine srcR_stR (by assumption) rfl (by hinr [Atom.InR₂]) (fun _ _ => ?_)
  | fail "vstepRSB: no in-block rule applies")

syntax "vrunRSB " ident : tactic
macro_rules
  | `(tactic| vrunRSB $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSB; try vnorm $h))))

end Brownfield.SRS

#print axioms Brownfield.SRS.load_bound
#print axioms Brownfield.SRS.store_R
#print axioms Brownfield.SRS.srcR_ldR
#print axioms Brownfield.SRS.srcR_stR
#print axioms Brownfield.SRS.srcR_iteB
