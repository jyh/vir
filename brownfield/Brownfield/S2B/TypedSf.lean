/-
  STATUS-vir row 594 stage 1 (PREDICTIONS-SUMCOPY-TYPED SY1–SY6): a TypingB derivation for sum_copy's FRAME-CAP term, by TypedS's
  store-capable checker (row 585's, unchanged). `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated by
  TypedCv's `retypeT` first, and the checker then types it by kernel evaluation. TypedSv's instance section, re-aimed: Γ₀ =
  [CAP_buf, CAP_src], one `ofInt .w32` bind (n), and a `bits 32` result (block 6 returns s).
-/
import Brownfield.S2B.TypedS
import Brownfield.SumCopyFcvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_buf, CAP_src]`, both caps (the frame and the caller's region). -/
def Γf : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its one `ofInt .w32` bind (n). -/
def sfArg : Atom₂ :=
  match SF.eSf 0 with
  | .letOp _ _ _ (.app _ x) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 6 returns s. -/
def sfTa : Ty₂ := (inferA (.base (.bits .w32) :: Γf) sfArg).getD tunit
def sfTr : Ty₂ := .base (.bits .w32)

def eTyF (n : Int) : Tm₂ := retypeT (sfTa, sfTr) Γf (SF.eSf n)

set_option maxRecDepth 200000 in
/-- SY1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyF (n : Int) : lowerT (eTyF n) = tl_sum_copy_fcv n := rfl

set_option maxRecDepth 200000 in
/-- SY2: the derivation, for every n (the store into the frame included). -/
theorem sf_typedB (n : Int) : HasTypeB Γf [true, true] (eTyF n) sfTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- SY3 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlF_untyped : checkT Γf [true, true] (SF.eSf 0) sfTr = false := by rfl

set_option maxRecDepth 200000 in
/-- SY3 (b): the result type is constrained. -/
theorem ctlF_tint : checkT Γf [true, true] (eTyF 0) tint = false := by rfl

set_option maxRecDepth 200000 in
/-- SY3 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlF_nostore : S2BT.checkT Γf [true, true] (eTyF 0) sfTr = false := by rfl

set_option maxRecDepth 200000 in
/-- SY4: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownF_untracked : checkT Γf [false, false] (eTyF 0) sfTr = true := by rfl

set_option maxRecDepth 200000 in
/-- SY5: C2's statics on the typed term. -/
theorem sf_wfB (n : Int) : Tm.wfB 2 (eTyF n) = true := rfl

set_option maxRecDepth 200000 in
theorem sf_fnOk (n : Int) : Tm.fnOk (eTyF n) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyF
#print axioms Brownfield.S2BS.sf_typedB
#print axioms Brownfield.S2BS.ctlF_untyped
#print axioms Brownfield.S2BS.ctlF_tint
#print axioms Brownfield.S2BS.ctlF_nostore
#print axioms Brownfield.S2BS.ownF_untracked
#print axioms Brownfield.S2BS.sf_wfB
#print axioms Brownfield.S2BS.sf_fnOk
