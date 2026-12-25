/- Row 813 PROBE (declared, not of record): sum_copy's loop succ case alone, with the frame EXPLICIT (cpyF f p pb i g0).
   The body is spliced from Brownfield/GreenSumCopyFcv.lean's loopF by a script; the tail rewrites the store by cpyF_succ. -/
import Brownfield.GreenSumCopyFcv

namespace Brownfield.SF
open VIRC VIRL1 VIRL2

/-- sum_copy's frame after its first i trips: cells pb … pb+i−1 hold src's cells p … p+i−1; every other cell is g's. -/
def cpyF (f : Int → Int) (p pb i : Int) (g : Int → Int) : Int → Int :=
  fun a => if pb ≤ a ∧ a < pb + i then f (p + (a - pb)) else g a

/-- The loop's store at cell i extends the copied prefix by one. -/
theorem cpyF_succ (f : Int → Int) (p pb i : Int) (g : Int → Int) (hi : 0 ≤ i) :
    Function.update (cpyF f p pb i g) (pb + (0 + i)) (f (p + (0 + i))) = cpyF f p pb (i + 1) g := by
  funext a
  simp only [Function.update_apply, cpyF]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The post with the frame's contents EXPLICIT: the answer, src unchanged, and the frame holding G. -/
def PostFx (p pb : Int) (L : Nat) (f : Int → Int) (m : Int) (G : Int → Int) : Atom₂ → Assn :=
  fun v σ => v = b32 (sumTo f p m) ∧ (RegionAt p L f ∗ RegionAt pb 16 G) σ

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem loopFc_succ (p pb n0 m : Int) (L : Nat) (f g0 : Int → Int) (hmL : m ≤ L) (hm0 : 0 ≤ m) (hm16 : m ≤ 16)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) (k : Nat)
    (ih : ∀ (i s : Int), k = (m - i).toNat → 0 ≤ i → i ≤ m → s = sumTo f p i → 0 ≤ s → s ≤ 255 * i →
      Triple (RegionAt p L f ∗ RegionAt pb 16 (cpyF f p pb i g0)) ((DlF.subst 0 (stL 3 n0 m s i p pb)).subst 0 FatF)
        (PostFx p pb L f m (cpyF f p pb m g0)))
    (i s : Int) (hk : k + 1 = (m - i).toNat) (hi0 : 0 ≤ i) (him : i ≤ m) (hs : s = sumTo f p i) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 255 * i) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 (cpyF f p pb i g0)) ((DlF.subst 0 (stL 3 n0 m s i p pb)).subst 0 FatF)
      (PostFx p pb L f m (cpyF f p pb m g0)) := by
  have hlt : i < m := by omega
  have hfi := hf (p + (0 + i))
  simp only [DlF, tl_sum_copy_fcv_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_true_rule rfl (by decide) ?_
  refine mopR (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
    (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hlt]) ?_
  refine app_fix_ruleF (v := stL 4 n0 m s i p pb) rfl ?_
  simp only [DlF, tl_sum_copy_fcv_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_true_rule rfl (by decide) ?_
  -- for.body: src[i] by sext/toIntS; ofInt 8; buf[i] := toIntU 8 of it; buf[i] read back; zext; s := s + it (chk addNsw).
  -- Each memory op is preceded by T's cap-var `letE (ret cap)`: one letRet_rule step (difference (3)).
  refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
    (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
    (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ldL (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [.const (.int (f (p + (0 + i))))]) (c := .bits .w8 (BitVec.ofInt 8 (f (p + (0 + i))))) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w8 _) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
    (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
    (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [.const (.bits .w8 (BitVec.ofInt 8 (f (p + (0 + i)))))]) (c := .int (f (p + (0 + i)))) rfl
    (by rw [constsOf_one, Option.bind_some]; exact toIntU8 hfi.1 hfi.2) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 0 + i) (w := f (p + (0 + i))) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
    (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
    (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ldR (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,
    Function.update_self, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [.const (.int (f (p + (0 + i))))]) (c := .bits .w8 (BitVec.ofInt 8 (f (p + (0 + i))))) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w8 _) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [.const (.bits .w8 (BitVec.ofInt 8 (f (p + (0 + i)))))])
    (c := .bits .w32 (BitVec.ofInt 32 (f (p + (0 + i))))) rfl
    (by rw [constsOf_one, Option.bind_some]; exact zext8_32 hfi.1 hfi.2) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine mopR (vs := [b32 s, .const (.bits .w32 (BitVec.ofInt 32 (f (p + (0 + i)))))])
    (c := .bits .w32 (BitVec.ofInt 32 (s + f (p + (0 + i))))) rfl
    (by rw [b32, constsOf_two, Option.bind_some]
        exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine app_fix_ruleF (v := stL 5 n0 m (s + f (p + (0 + i))) i p pb) rfl ?_
  simp only [DlF, tl_sum_copy_fcv_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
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
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine app_fix_ruleF (v := stL 3 n0 m (s + f (p + (0 + i))) (i + 1) p pb) rfl ?_
  have hs' : s + f (p + (0 + i)) = sumTo f p (i + 1) := by rw [sumTo_succ f p i hi0, hs, Int.zero_add]
  rw [cpyF_succ f p pb i g0 hi0]
  exact ih (i + 1) (s + f (p + (0 + i))) (by omega) (by omega) (by omega) hs' (by omega) (by omega)

end Brownfield.SF

#print axioms Brownfield.SF.cpyF_succ
#print axioms Brownfield.SF.loopFc_succ
