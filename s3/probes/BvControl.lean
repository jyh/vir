/-
  O95, RESULTS-18 MI7 (DECLARATIONS-S3 Addendum 32): the fixed-width layer's own `bv_decide` control.
  OUTSIDE the scored lib: S3.lean does not import this file, and no scored file imports it.
  Each fact below is one of S3.ModRep's HAND-PROVED lemmas at a fixed width, stated with ModRep's own definitions (`sxW`, `zxW`,
  `rep`). The layer proves each one generically in n by hand; `bv_decide` decides fixed widths only, so the control instantiates.
  Each fact is closed by `first | bv_decide | sorry`, and its `#print axioms` says which path closed it:
    - within propext · Classical.choice · Quot.sound  ⇒ NORMALISER (no SAT step);
    - an axiom whose name contains `bv_decide` or `ofReduceBool`  ⇒ SAT (a native axiom, outside the build law's three);
    - `sorryAx`  ⇒ NOT CLOSED by `bv_decide`.
  The ties (`sxW_8` …) unfold ModRep's definitions at a literal width by `rfl`. They carry no `sorry`, so a tie that fails is a
  build error, never a misread fact.
  The normaliser control is the spike's `a + b - b = a`, which the spike measured closing with no SAT step.
-/
import S3.ModRep
import Std.Tactic.BVDecide

namespace BvControl
open VIRC S3

/-! ## Ties: ModRep's definitions at a literal width -/
theorem sxW_8 (x : W) : sxW 8 x = (x <<< (56 : Nat)).sshiftRight 56 := rfl
theorem sxW_16 (x : W) : sxW 16 x = (x <<< (48 : Nat)).sshiftRight 48 := rfl
theorem sxW_32 (x : W) : sxW 32 x = (x <<< (32 : Nat)).sshiftRight 32 := rfl
theorem zxW_8 (x : W) : zxW 8 x = x &&& BitVec.ofNat 64 255 := rfl
theorem zxW_16 (x : W) : zxW 16 x = x &&& BitVec.ofNat 64 65535 := rfl
theorem zxW_32 (x : W) : zxW 32 x = x &&& BitVec.ofNat 64 4294967295 := rfl
theorem rep_32 (a : BitVec 32) : rep a = a.setWidth 64 := rfl

/-! ## The facts (ModRep's lemma at the width named) -/
/-- `sxW_eq` at 8. -/
theorem sxW_eq_8 (x : W) : sxW 8 x = (x.setWidth 8).signExtend 64 := by
  rw [sxW_8]; first | bv_decide | sorry
/-- `sxW_eq` at 16. -/
theorem sxW_eq_16 (x : W) : sxW 16 x = (x.setWidth 16).signExtend 64 := by
  rw [sxW_16]; first | bv_decide | sorry
/-- `sxW_eq` at 32 (the spike's `sext_by_shifts` shape). -/
theorem sxW_eq_32 (x : W) : sxW 32 x = (x.setWidth 32).signExtend 64 := by
  rw [sxW_32]; first | bv_decide | sorry
/-- `zxW_eq` at 8. -/
theorem zxW_eq_8 (x : W) : zxW 8 x = (x.setWidth 8).setWidth 64 := by
  rw [zxW_8]; first | bv_decide | sorry
/-- `zxW_eq` at 16. -/
theorem zxW_eq_16 (x : W) : zxW 16 x = (x.setWidth 16).setWidth 64 := by
  rw [zxW_16]; first | bv_decide | sorry
/-- `zxW_eq` at 32. -/
theorem zxW_eq_32 (x : W) : zxW 32 x = (x.setWidth 32).setWidth 64 := by
  rw [zxW_32]; first | bv_decide | sorry
/-- `zx_add` at 32. -/
theorem zx_add_32 (a b : BitVec 32) : zxW 32 (rep a + rep b) = rep (a + b) := by
  rw [zxW_32, rep_32, rep_32, rep_32]; first | bv_decide | sorry
/-- `zx_sub` at 32. -/
theorem zx_sub_32 (a b : BitVec 32) : zxW 32 (rep a - rep b) = rep (a - b) := by
  rw [zxW_32, rep_32, rep_32, rep_32]; first | bv_decide | sorry
/-- `zx_neg` at 32. -/
theorem zx_neg_32 (a : BitVec 32) : zxW 32 (-rep a) = rep (-a) := by
  rw [zxW_32, rep_32, rep_32]; first | bv_decide | sorry
/-- `zx_not` at 32. -/
theorem zx_not_32 (a : BitVec 32) : zxW 32 (~~~rep a) = rep (~~~a) := by
  rw [zxW_32, rep_32, rep_32]; first | bv_decide | sorry
/-- `sx_setWidth` at 32. -/
theorem sx_setWidth_32 (x : W) : (sxW 32 x).setWidth 32 = x.setWidth 32 := by
  rw [sxW_32]; first | bv_decide | sorry
/-- `sdiv_guard_zero`, as ModRep states it (already at 64). -/
theorem sdiv_guard_zero_64 (M A B : W) : (M ^^^ A) ||| ~~~B = 0 ↔ A = M ∧ B = BitVec.allOnes 64 := by
  first | bv_decide | sorry

/-! ## The normaliser control (the spike's; expected within the three) -/
theorem ctl_norm (a b : BitVec 64) : a + b - b = a := by
  first | bv_decide | sorry

end BvControl

#print axioms BvControl.sxW_8
#print axioms BvControl.zxW_32
#print axioms BvControl.rep_32
#print axioms BvControl.sxW_eq_8
#print axioms BvControl.sxW_eq_16
#print axioms BvControl.sxW_eq_32
#print axioms BvControl.zxW_eq_8
#print axioms BvControl.zxW_eq_16
#print axioms BvControl.zxW_eq_32
#print axioms BvControl.zx_add_32
#print axioms BvControl.zx_sub_32
#print axioms BvControl.zx_neg_32
#print axioms BvControl.zx_not_32
#print axioms BvControl.sx_setWidth_32
#print axioms BvControl.sdiv_guard_zero_64
#print axioms BvControl.ctl_norm
