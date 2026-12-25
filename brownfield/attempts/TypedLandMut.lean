/- STATUS-vir row 518, RED FIRST (PREDICTIONS-LAND L5, as corrected at 5169bb0). Not part of the library. This is TypedLand.lean's
   Triple with the answer stated as C's `||` (1 if 0 < a ∨ 0 < b) instead of `&&`. Declared in this header BEFORE its build (bf-056):
   EXACTLY TWO errors, at the two leaves where `&&` and `||` differ. One is the a > 0, b ≤ 0 leaf; the other is the a ≤ 0 leaf, where
   the proof never reads b. Everything else elaborates: the agent's annotation function, the unfolding, every operator and branch
   step.
   bf-056 went red for the WRONG reason: 7 errors, all from a bare `emp`. The name is `VIRL2.Assn.emp`, and under autoImplicit an
   unknown lowercase name in a signature is bound as a variable. Repaired: `Assn.emp`, and `set_option autoImplicit false`. The
   declaration above is unchanged, and the re-run is bf-057. -/
import Brownfield.TypedProbe
import Brownfield.TL_land_nd

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

def opTyM : VIRL2.Op → Ty₂
  | .m q => .base q.res
  | .alloc => VIRL2.tcap
  | .load => VIRL2.tint
  | .store => VIRL2.tcap
  | .free => VIRL2.tunit

mutual
def tyAM (τf τr τe : Ty₂) : Opd → Atom₂
  | .var n => .var n
  | .const c => .const c
  | .prim p os => .prim p (tyLM τf τr τe os)
  | .code false b => .lam τf (tyTM τf τr τe b)
  | .code true b => .fix τf τr (tyTM τf τr τe b)
  | .pair o₁ o₂ => .pair (tyAM τf τr τe o₁) (tyAM τf τr τe o₂)
  | .fst o => .fst (tyAM τf τr τe o)
  | .snd o => .snd (tyAM τf τr τe o)
  | .inl o => .inl τf (tyAM τf τr τe o)
  | .inr o => .inr τf (tyAM τf τr τe o)
def tyLM (τf τr τe : Ty₂) : List Opd → List Atom₂
  | [] => []
  | o :: os => tyAM τf τr τe o :: tyLM τf τr τe os
def tyTM (τf τr τe : Ty₂) : Code → Tm₂
  | .ret o => .ret (tyAM τf τr τe o)
  | .letE c₁ c₂ => .letE τe (tyTM τf τr τe c₁) (tyTM τf τr τe c₂)
  | .letOp op os k => .letOp op (tyLM τf τr τe os) (opTyM op) (tyTM τf τr τe k)
  | .app f x => .app (tyAM τf τr τe f) (tyAM τf τr τe x)
  | .ite o c₁ c₂ => .ite (tyAM τf τr τe o) (tyTM τf τr τe c₁) (tyTM τf τr τe c₂)
  | .case o c₁ c₂ => .case (tyAM τf τr τe o) (tyTM τf τr τe c₁) (tyTM τf τr τe c₂)
end

abbrev τLM : Ty₂ := .prod VIRL2.tint (.prod b32T (.prod b32T (.prod b32T (.prod b32T (.prod (.base .bool) VIRL2.tint)))))
def eLM (a b : Int) : Tm₂ := tyTM τLM b32T b32T (tl_land_nd a b)

theorem cmp0M {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    (MOp.cmp .slt .w32).apply [.bits .w32 (BitVec.ofNat Width.w32.n 0), .bits .w32 (BitVec.ofInt 32 x)]
      = some (.bool (decide (0 < x))) := by
  have h := cmp_slt32 (a := 0) (b := x) (by decide) (by decide) h1 h2
  rwa [show BitVec.ofInt 32 0 = (BitVec.ofNat Width.w32.n 0 : BitVec 32) by decide] at h

theorem letE_ret_tailM {c : VIRL2.Const} {R : Atom₂ → Assn} (hR : ∀ σ, Assn.emp σ → R (.const c) σ) :
    ∀ v, Triple ((fun w σ => w = .const c ∧ Assn.emp σ) v) ((Tm.ret (.var 0) : Tm₂).subst 0 v) R := by
  intro v σ σf hP hd hwf
  obtain ⟨rfl, hemp⟩ := hP
  exact ret_rule' (P := Assn.emp) rfl hR σ σf hemp hd hwf

/-- MUTANT: C's `||`, not `&&`. -/
abbrev PostLandM (a b : Int) : Atom₂ → Assn :=
  fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∨ 0 < b then 1 else 0))) ∧ Assn.emp σ

theorem eLM_triple (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) : Triple Assn.emp (eLM a b) (PostLandM a b) := by
  simp only [eLM, tl_land_nd, tl_land_nd_body, tyTM, tyAM, tyLM, opTyM]
  refine mopR (vs := [.const (.int a)]) (c := .bits .w32 (BitVec.ofInt 32 a)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 a) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  refine mopR (vs := [.const (.int b)]) (c := .bits .w32 (BitVec.ofInt 32 b)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 b) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  refine app_fix_rule_gen rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  refine ite_true_rule rfl (by decide) ?_
  refine mopR (vs := [.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)), .const (.bits .w32 (BitVec.ofInt 32 a))])
    (c := .bool (decide (0 < a))) rfl (by rw [constsOf_two, Option.bind_some]; exact cmp0M ha1 ha2) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  by_cases hA : 0 < a
  · refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hA]) ?_
    refine app_fix_rule_gen rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine mopR (vs := [.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)), .const (.bits .w32 (BitVec.ofInt 32 b))])
      (c := .bool (decide (0 < b))) rfl (by rw [constsOf_two, Option.bind_some]; exact cmp0M hb1 hb2) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine app_fix_rule_gen rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    by_cases hB : 0 < b
    · exact letE_rule (Q := fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n 1)) ∧ Assn.emp σ)
        (ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hB]) (ret_rule' rfl (fun σ h => ⟨rfl, h⟩)))
        (letE_ret_tailM (fun σ h => ⟨by simp [hA, hB], h⟩))
    · exact letE_rule (Q := fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n 0)) ∧ Assn.emp σ)
        (ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hB]) (ret_rule' rfl (fun σ h => ⟨rfl, h⟩)))
        (letE_ret_tailM (fun σ h => ⟨by simp [hA, hB], h⟩))
  · refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hA]) ?_
    refine app_fix_rule_gen rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    exact letE_rule (Q := fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n 0)) ∧ Assn.emp σ)
      (ite_false_rule rfl (by decide) (ret_rule' rfl (fun σ h => ⟨rfl, h⟩)))
      (letE_ret_tailM (fun σ h => ⟨by simp [hA], h⟩))

end Brownfield

#print axioms Brownfield.eLM_triple
