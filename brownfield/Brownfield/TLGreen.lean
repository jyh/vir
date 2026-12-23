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

/-! The loop: T's dispatcher entered at tag 3 with i of m done, by induction on the remaining trip count (Green.lean's `loop`). -/

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem loopL (p pb n0 m : Int) (L : Nat) (f : Int → Int) (hmL : m ≤ L) (hm0 : 0 ≤ m) (hm16 : m ≤ 16)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    ∀ (k : Nat) (i s : Int) (g : Int → Int), k = (m - i).toNat → 0 ≤ i → i ≤ m →
      s = sumTo f p i → 0 ≤ s → s ≤ 255 * i →
      Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((DlL.subst 0 (stL 3 n0 m s i p pb)).subst 0 FatL) (PostL p L f m) := by
  intro k
  induction k with
  | zero =>
    intro i s g hk hi0 him hs hs0 hs1
    have him' : i = m := by omega
    subst him'
    exact loopL_exit p pb n0 i s i L f g hi0 hm16 hi0 (le_refl _) hm16 hs0 (by omega) hs
  | succ k ih =>
    intro i s g hk hi0 him hs hs0 hs1
    have hlt : i < m := by omega
    have hfi := hf (p + (0 + i))
    simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine mopR (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
      (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hlt]) ?_
    refine app_fix_ruleL (v := stL 4 n0 m s i p pb) rfl ?_
    simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    -- for.body: src[i] by sext/toIntS; ofInt 8; buf[i] := toIntU 8 of it; buf[i] read back; zext; s := s + it (chk addNsw)
    refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
      (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ldL (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [.const (.int (f (p + (0 + i))))]) (c := .bits .w8 (BitVec.ofInt 8 (f (p + (0 + i))))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w8 _) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
      (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [.const (.bits .w8 (BitVec.ofInt 8 (f (p + (0 + i)))))]) (c := .int (f (p + (0 + i)))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntU8 hfi.1 hfi.2) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine stR (j := 0 + i) (w := f (p + (0 + i))) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
      (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ldR (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,
      Function.update_self]
    refine mopR (vs := [.const (.int (f (p + (0 + i))))]) (c := .bits .w8 (BitVec.ofInt 8 (f (p + (0 + i))))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w8 _) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [.const (.bits .w8 (BitVec.ofInt 8 (f (p + (0 + i)))))])
      (c := .bits .w32 (BitVec.ofInt 32 (f (p + (0 + i))))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact zext8_32 hfi.1 hfi.2) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine mopR (vs := [b32 s, .const (.bits .w32 (BitVec.ofInt 32 (f (p + (0 + i)))))])
      (c := .bits .w32 (BitVec.ofInt 32 (s + f (p + (0 + i))))) rfl
      (by rw [b32, constsOf_two, Option.bind_some]
          exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine app_fix_ruleL (v := stL 5 n0 m (s + f (p + (0 + i))) i p pb) rfl ?_
    simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    -- for.inc: i := i + 1 (chk addNsw)
    refine mopR (vs := [b32 i, .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))]) (c := .bits .w32 (BitVec.ofInt 32 (i + 1))) rfl
      (by rw [b32, constsOf_two, Option.bind_some]
          exact addNsw32 (b := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine app_fix_ruleL (v := stL 3 n0 m (s + f (p + (0 + i))) (i + 1) p pb) rfl ?_
    have hs' : s + f (p + (0 + i)) = sumTo f p (i + 1) := by rw [sumTo_succ f p i hi0, hs, Int.zero_add]
    exact ih (i + 1) (s + f (p + (0 + i))) (Function.update g (pb + (0 + i)) (f (p + (0 + i)))) (by omega) (by omega)
      (by omega) hs' (by omega) (by omega)

end Brownfield

#print axioms Brownfield.mopR
#print axioms Brownfield.loopL_exit
#print axioms Brownfield.loopL
