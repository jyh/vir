/-
  STATUS-vir row 513 (PREDICTIONS-TL-GREEN G2): BF5 over T's LAYER term for sum_copy (TL_sum_copy.lean). It follows Green.lean
  step for step and reuses its region rules (ldL, ldR, stR, freeR, allocL) and its ite/letRet rules. What is new here: the state
  holds n, m, s and i as `bits 32` (`stL`), each layer operator is one `mopR` step (Mop.lean's `mop_at`), and each step's value
  comes from a brick in TLOps.lean.
  Built incrementally: this first part is the helpers and the loop's zero-trip case (tag 3, then tag 6: free, ret).
-/
import Brownfield.Green
import Brownfield.Mop
import Brownfield.TLOps
import Brownfield.TLLift

namespace Brownfield
open VIRC VIRL1 VIRL2

def DlL : Tm₂ := raiseT tl_sum_copy_body
def FatL : Atom₂ := .fix tunit tunit DlL

theorem app_fix_ruleL {P : Assn} {a v : Atom₂} {Q : Atom₂ → Assn} (hv : Atom.eval a = some v)
    (h : Triple P ((DlL.subst 0 v).subst 0 FatL) Q) : Triple P (.app FatL a) Q :=
  pure_step_rule (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := DlL) rfl hv)
    (det_app (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := DlL) rfl hv)) h

/-- One layer operator: its arguments evaluate to constants, `MOp.apply` answers `c`, and the continuation runs on `c`. -/
theorem mopR {P : Assn} {q : MOp} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {vs : List Atom₂} {c : Const}
    (hvs : Atom.evalL as = some vs) (hq : (VIRL1.constsOf vs).bind q.apply = some c)
    (hk : Triple P (e.subst 0 (.const c)) Q) : Triple P (.letOp (.m q) as τ e) Q :=
  letOp_rule hvs (mop_at q vs c hq) (fun _ => pre_pure (fun hv => by subst hv; exact hk))

/-- A `bits 32` constant holding the i32 value x. -/
def b32 (x : Int) : Atom₂ := .const (.bits .w32 (BitVec.ofInt 32 x))

/-- The dispatcher's argument in the layer term: tag k, then [n, m, s, i] as `bits 32`, the src and buf caps, the tail. -/
def stL (k n0 m s i p pb : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (b32 n0) (.pair (b32 m) (.pair (b32 s) (.pair (b32 i)
    (.pair (.const (.cap p)) (.pair (.const (.cap pb)) (.const (.int 0))))))))

/-- BF5's postcondition, with the answer as a `bits 32`. -/
def PostL (p : Int) (L : Nat) (f : Int → Int) (m : Int) : Atom₂ → Assn :=
  fun v σ => v = b32 (sumTo f p m) ∧ RegionAt p L f σ

/-! The loop's zero-trip case: i = m, so tag 3's compare is false, then tag 6 frees buf and returns s. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem loopL_exit (p pb n0 m s i : Int) (L : Nat) (f : Int → Int) (g : Int → Int)
    (hm0 : 0 ≤ m) (hm16 : m ≤ 16) (hi0 : 0 ≤ i) (him : m ≤ i) (hi16 : i ≤ 16) (hs0 : 0 ≤ s) (hs1 : s ≤ 4080)
    (hsv : s = sumTo f p m) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((DlL.subst 0 (stL 3 n0 m s i p pb)).subst 0 FatL) (PostL p L f m) := by
  have hge : ¬ i < m := by omega
  simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_true_rule rfl (by decide) ?_
  refine mopR (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
    (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hge]) ?_
  refine app_fix_ruleL (v := stL 6 n0 m s i p pb) rfl ?_
  simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_true_rule rfl (by decide) ?_
  refine freeR rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ret_rule' rfl (fun σ hσ => ⟨?_, hσ⟩)
  simp only [b32, hsv]

end Brownfield

#print axioms Brownfield.mopR
#print axioms Brownfield.loopL_exit
