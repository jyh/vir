/-
  [row 743 stages 1+2, PREDICTIONS-HARDENED-SJ-1: DERIVED from TypedSf.lean by ordered renames for the HARDENED (`--movechk --poison-join --movechk-formed`) sum_copy; no proof edit]
  STATUS-vir row 594 stage 1 (PREDICTIONS-SUMCOPY-TYPED SY1–SY6): a TypingB derivation for sum_copy's FRAME-CAP term, by TypedS's
  store-capable checker (row 585's, unchanged). `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated by
  TypedCv's `retypeT` first, and the checker then types it by kernel evaluation. TypedSv's instance section, re-aimed: Γ₀ =
  [CAP_buf, CAP_src], one `ofInt .w32` bind (n), and a `bits 32` result (block 6 returns s).
-/
import Brownfield.S2B.TypedS
import Brownfield.SumCopyFcvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_buf, CAP_src]`, both caps (the frame and the caller's region). -/
def Γsfj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its one `ofInt .w32` bind (n). -/
def sfjArg : Atom₂ :=
  match SFJ.eSf 0 with
  | .letOp _ _ _ (.app _ x) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 6 returns s. -/
def sfjTa : Ty₂ := (inferA (.base (.bits .w32) :: Γsfj) sfjArg).getD tunit
def sfjTr : Ty₂ := .base (.bits .w32)

def eTySfj (n : Int) : Tm₂ := retypeT (sfjTa, sfjTr) Γsfj (SFJ.eSf n)

set_option maxRecDepth 200000 in
/-- SY1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tySfj (n : Int) : lowerT (eTySfj n) = tl_sum_copy_fcvj n := rfl

set_option maxRecDepth 200000 in
/-- SY2: the derivation, for every n (the copy's store into the frame and T's 16 poison-fill stores included). -/
theorem sfj_typedB (n : Int) : HasTypeB Γsfj [true, true] (eTySfj n) sfjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- SY3 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlSfj_untyped : checkT Γsfj [true, true] (SFJ.eSf 0) sfjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- SY3 (b): the result type is constrained. -/
theorem ctlSfj_tint : checkT Γsfj [true, true] (eTySfj 0) tint = false := by rfl

set_option maxRecDepth 200000 in
/-- SY3 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlSfj_nostore : S2BT.checkT Γsfj [true, true] (eTySfj 0) sfjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- SY4: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownSfj_untracked : checkT Γsfj [false, false] (eTySfj 0) sfjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- SY5: C2's statics on the typed term. -/
theorem sfj_wfB (n : Int) : Tm.wfB 2 (eTySfj n) = true := rfl

set_option maxRecDepth 200000 in
theorem sfj_fnOk (n : Int) : Tm.fnOk (eTySfj n) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tySfj
#print axioms Brownfield.S2BS.sfj_typedB
#print axioms Brownfield.S2BS.ctlSfj_untyped
#print axioms Brownfield.S2BS.ctlSfj_tint
#print axioms Brownfield.S2BS.ctlSfj_nostore
#print axioms Brownfield.S2BS.ownSfj_untracked
#print axioms Brownfield.S2BS.sfj_wfB
#print axioms Brownfield.S2BS.sfj_fnOk
