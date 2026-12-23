/-
  STATUS-vir row 600 stage 1 (PREDICTIONS-M2-TYPED MT1, MT3–MT6): a TypingB derivation for m2's cap-var term (sudo's fixed
  unescape_one loop with its two room checks removed), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every
  binder `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedUv's instance section, re-aimed: one `ofInt .w64` bind (size) before the fix, and a POINTER result `prod tbool tint`.
-/
import Brownfield.S2B.TypedS
import Brownfield.UnescM2CvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_from, CAP_user_args]`, both caps. -/
def Γm : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its one `ofInt .w64` bind (size). -/
def mvArg : Atom₂ :=
  match MV.eMv 0 with
  | .letOp _ _ _ (.app _ x) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is a POINTER: the default block returns
  `pair (bool true) o`, an offset into user_args. -/
def mvTa : Ty₂ := (inferA (.base (.bits .w64) :: Γm) mvArg).getD tunit
def mvTr : Ty₂ := .prod tbool tint

def eTyM (size : Int) : Tm₂ := retypeT (mvTa, mvTr) Γm (MV.eMv size)

set_option maxRecDepth 200000 in
/-- MT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyM (size : Int) : lowerT (eTyM size) = tl_unesc_m2_mcv size := rfl

set_option maxRecDepth 200000 in
/-- MT3: the derivation, for every size (the 10 stores and the pointer return included). -/
theorem mv_typedB (size : Int) : HasTypeB Γm [true, true] (eTyM size) mvTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- MT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlM_untyped : checkT Γm [true, true] (MV.eMv 0) mvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- MT4 (b): the result type is constrained: strlcpy's `bits 64` is refused. -/
theorem ctlM_bits : checkT Γm [true, true] (eTyM 0) (.base (.bits .w64)) = false := by rfl

set_option maxRecDepth 200000 in
/-- MT4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlM_nostore : S2BT.checkT Γm [true, true] (eTyM 0) mvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- MT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownM_untracked : checkT Γm [false, false] (eTyM 0) mvTr = true := by rfl

set_option maxRecDepth 200000 in
/-- MT6: C2's statics on the typed term. -/
theorem mv_wfB (size : Int) : Tm.wfB 2 (eTyM size) = true := rfl

set_option maxRecDepth 200000 in
theorem mv_fnOk (size : Int) : Tm.fnOk (eTyM size) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyM
#print axioms Brownfield.S2BS.mv_typedB
#print axioms Brownfield.S2BS.ctlM_untyped
#print axioms Brownfield.S2BS.ctlM_bits
#print axioms Brownfield.S2BS.ctlM_nostore
#print axioms Brownfield.S2BS.ownM_untracked
#print axioms Brownfield.S2BS.mv_wfB
#print axioms Brownfield.S2BS.mv_fnOk
