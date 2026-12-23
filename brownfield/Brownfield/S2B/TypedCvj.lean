/-
  [row 750 crc32 stages 1-3, PREDICTIONS-HARDENED-CJ-1: DERIVED from TypedCv.lean by token renames (tools/mk_crc32_cvj_s123.py) for the HARDENED (`--cap-var --poison-join`) term; then by hand: the INSTANCE section only, TypedCv's generic checker imported, not redeclared]
  STATUS-vir row 570 (PREDICTIONS-S2B-TYPED, SURVEY-S2B-TYPING §4 part (ii)): a TypingB derivation for crc32_z's cap-var term.
  `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated first (`retypeT`: a letOp by its operator, a letE by
  `inferT` of its bound term, the one fix by its argument tuple and `bits 64`). Then a Bool checker for TypingB (`checkT`), proved
  sound, types it by kernel evaluation.
-/
import Brownfield.S2B.TypedCv
import Brownfield.GreenCrc32CvJ

namespace Brownfield.S2BT
open VIRC VIRL1 VIRL2

/-! ## The instance: crc32_z's cap-var term, typed -/

/-- Γ₀ (T's `--cap-var` header): `[CAP_crc_table, CAP_buf]`, both caps. -/
def Γcj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under the two `ofInt .w64` binds. -/
def cvjArg : Atom₂ :=
  match CVSJ.eCvj 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 64` (as the plain's: RefuteCrc32Cv.lean's run ends `doneB64`). -/
def cvjTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γcj) cvjArg).getD tunit
def cvjTr : Ty₂ := .base (.bits .w64)

def eTyj (crc len : Int) : Tm₂ := retypeT (cvjTa, cvjTr) Γcj (CVSJ.eCvj crc len)

set_option maxRecDepth 200000 in
/-- TY1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyj (crc len : Int) : lowerT (eTyj crc len) = tl_crc32_cvj crc len := rfl

set_option maxRecDepth 200000 in
/-- TY3: the derivation, for every crc and len. -/
theorem cvj_typedB (crc len : Int) : HasTypeB Γcj [true, true] (eTyj crc len) cvjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TY4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlj_untyped : checkT Γcj [true, true] (CVSJ.eCvj 0 0) cvjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TY4 (b): the result type is constrained. -/
theorem ctlj_tint : checkT Γcj [true, true] (eTyj 0 0) tint = false := by rfl

set_option maxRecDepth 200000 in
/-- TY5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownj_untracked : checkT Γcj [false, false] (eTyj 0 0) cvjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TY6: C2's statics on the typed term. -/
theorem cvj_wfB (crc len : Int) : Tm.wfB 2 (eTyj crc len) = true := rfl

set_option maxRecDepth 200000 in
theorem cvj_fnOk (crc len : Int) : Tm.fnOk (eTyj crc len) = true := rfl

end Brownfield.S2BT

#print axioms Brownfield.S2BT.lift_tyj
#print axioms Brownfield.S2BT.cvj_typedB
#print axioms Brownfield.S2BT.ctlj_untyped
#print axioms Brownfield.S2BT.ctlj_tint
#print axioms Brownfield.S2BT.ownj_untracked
#print axioms Brownfield.S2BT.cvj_wfB
#print axioms Brownfield.S2BT.cvj_fnOk
