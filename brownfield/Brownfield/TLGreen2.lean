/-
  STATUS-vir row 513 (PREDICTIONS-TL-GREEN G2), part 2: BF5 over T's LAYER term for sum_copy, whole: the `ofInt` entry, the entry
  block (alloc, `cmp slt 16 n`), the clamp to m = min n 16, then TLGreen's `loopL`, and the carry to S1 as Green.lean's
  `green_s1`. Kept apart from TLGreen.lean so that `loopL` (about 12 min of elaboration) is not re-elaborated.
  The contract is BF5's (src a live region of L ≥ min n 16 cells in 0..255) with n an i32, as C's `int32_t n` is.
-/
import Brownfield.TLGreen

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The lifted layer program: n enters by `ofInt 32`, then T's dispatcher on its initial state. -/
theorem eSumL_eq (p n : Int) : raiseT (tl_sum_copy p n) = .letOp (.m (.ofInt .w32)) [.const (.int n)] tunit
    (.app FatL (.pair (.const (.int 0)) (.pair (.var 0) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)))
      (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)))
        (.pair (.const (.cap p)) (.pair (.const (.int 0)) (.const (.int 0)))))))))) := rfl

/-- The dispatcher is closed, so substitution leaves it alone (C2's well-formedness, read by `rfl`). -/
theorem FatL_subst (k : Nat) (v : Atom₂) : FatL.subst k v = FatL := Atom.subst_wfB FatL (n := 0) v rfl (Nat.zero_le k)

/- The loop's exit for any i ≥ m on the i32 range (n < 0 included): tag 3's compare is false, tag 6 frees buf, returns s. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem loopL_exit2 (p pb n0 m s i : Int) (L : Nat) (f : Int → Int) (g : Int → Int)
    (hm1 : -2147483648 ≤ m) (hm2 : m < 2147483648) (hi1 : -2147483648 ≤ i) (hi2 : i < 2147483648) (hge : ¬ i < m)
    (hsv : s = sumTo f p m) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((DlL.subst 0 (stL 3 n0 m s i p pb)).subst 0 FatL) (PostL p L f m) := by
  simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_true_rule rfl (by decide) ?_
  refine mopR (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
    (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 hi1 hi2 hm1 hm2) ?_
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

/-- From tag 3 with nothing summed yet: `loopL` when 0 ≤ m, the exit when m < 0. -/
theorem fromTag3 (p pb n0 m : Int) (L : Nat) (f : Int → Int) (g : Int → Int) (hm1 : -2147483648 ≤ m) (hm16 : m ≤ 16)
    (hmL : m ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((DlL.subst 0 (stL 3 n0 m 0 0 p pb)).subst 0 FatL) (PostL p L f m) := by
  by_cases hm0 : 0 ≤ m
  · exact loopL p pb n0 m L f hmL hm0 hm16 hf _ 0 0 g rfl le_rfl hm0 (sumTo_zero f p).symm le_rfl (by omega)
  · have hz : sumTo f p m = 0 := by
      have : m.toNat = 0 := by omega
      simp [sumTo, this, sumN]
    exact loopL_exit2 p pb n0 m 0 0 L f g hm1 (by omega) (by omega) (by omega) (by omega) hz.symm

/- BF5 over the layer term, from the program's own entry. -/

/-- The initial state after the ofInt entry: tag 0, n, three zeros, src, and the tail. -/
def st0L (n p : Int) : Atom₂ :=
  .pair (.const (.int 0)) (.pair (b32 n) (.pair (b32 0) (.pair (b32 0) (.pair (b32 0)
    (.pair (.const (.cap p)) (.pair (.const (.int 0)) (.const (.int 0))))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem greenL (p n : Int) (L : Nat) (f : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f) (raiseT (tl_sum_copy p n)) (PostL p L f (min n 16)) := by
  rw [eSumL_eq]
  refine mopR (vs := [.const (.int n)]) (c := .bits .w32 (BitVec.ofInt 32 n)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 n) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, FatL_subst, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    Nat.reduceEqDiff]
  refine app_fix_ruleL (v := st0L n p) rfl ?_
  simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ite_true_rule rfl (by decide) ?_
  -- entry: buf := alloc 16; c := 16 < n; if c then tag 1 (m := 16) else tag 2 (m := n)
  refine allocL (fun pb => ?_)
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine mopR (vs := [b32 16, b32 n]) (c := .bool (decide (16 < n))) rfl
    (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) hn1 hn2) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  by_cases hn : 16 < n
  · refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_ruleL (v := stL 1 n n 0 0 p pb) rfl ?_
    simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleL (v := stL 2 n 16 0 0 p pb) rfl ?_
    simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleL (v := stL 3 n 16 0 0 p pb) rfl ?_
    have hm : min n 16 = 16 := by omega
    rw [hm]
    exact fromTag3 p pb n 16 L f _ (by omega) le_rfl (by omega) hf
  · refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_ruleL (v := stL 2 n n 0 0 p pb) rfl ?_
    simp only [DlL, tl_sum_copy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleL (v := stL 3 n n 0 0 p pb) rfl ?_
    have hm : min n 16 = n := by omega
    rw [hm]
    exact fromTag3 p pb n n L f _ hn1 (by omega) (by omega) hf

/-- BF5 over the layer term, carried to S1 by `s1_refines` (partial correctness, as `Triple` is), as Green.lean's `green_s1`. -/
theorem greenL_s1 (p n : Int) (L : Nat) (f : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hσ : RegionAt p L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a : Atom₂) (σ' : Store) (hrun : Steps₂ (raiseT (tl_sum_copy p n), σ ⊎ σf) (.ret a, σ')) :
    ∃ k, IRN k (.run (tl_sum_copy p n) [] [], σ ⊎ σf)
      (.done (.const (.bits .w32 (BitVec.ofInt 32 (sumTo f p (min n 16))))), σ') := by
  obtain ⟨-, hpost⟩ := greenL p n L f hn1 hn2 hL hf σ σf hσ hd hwf
  obtain ⟨v, σq, hv, -, -, -, hq⟩ := hpost a σ' hrun
  obtain ⟨-, hret, -, -⟩ := s1_refines (raiseT (tl_sum_copy p n)) (tl_frag_sum_copy p n) (σ ⊎ σf)
  obtain ⟨k, hk⟩ := hret a σ' v hrun hv
  rw [hq.1] at hk
  exact ⟨k, by simpa [tl_lift_sum_copy, valOf, b32] using hk⟩

end Brownfield

#print axioms Brownfield.loopL_exit2
#print axioms Brownfield.fromTag3
#print axioms Brownfield.greenL
#print axioms Brownfield.greenL_s1
