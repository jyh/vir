/-
  STATUS-vir row 722 cares_encode_fixed stage 1 (PREDICTIONS-CARES-ENCODE-FIXED-TYPED FT1, FT3–FT6): a TypingB derivation for
  c-ares 1.12.0's writer's cap-var term, by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedKv's instance (tools/mk_cares_encode_fixed_typed.py), re-aimed: TWO caps, NO parameters, a `bits 32` result, six stores.
-/
import Brownfield.S2B.TypedS
import Brownfield.CaresEncodeFixedCvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_name, CAP_q0]`, both caps. -/
def Γe : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def fvArg : Atom₂ :=
  match FV.eFv with
  | .app _ x => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 32 (the default) returns
  retval. -/
def fvTa : Ty₂ := (inferA Γe fvArg).getD tunit
def fvTr : Ty₂ := .base (.bits .w32)

def eTyE : Tm₂ := retypeT (fvTa, fvTr) Γe FV.eFv

set_option maxRecDepth 200000 in
/-- FT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyE : lowerT eTyE = tl_cares_encode_fixed_mcv := rfl

set_option maxRecDepth 200000 in
/-- FT3: the derivation (its 23 loads, six stores and the `bits 32` return included). -/
theorem fv_typedB : HasTypeB Γe [true, true] eTyE fvTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- FT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlE_untyped : checkT Γe [true, true] FV.eFv fvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- FT4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlE_pair : checkT Γe [true, true] eTyE (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- FT4 (c): crc32's checker, which refuses every store, REFUSES this term (its six stores), so the store clause is
  load-bearing here (the two checkers differ in that clause only). -/
theorem ctlE_nostore : S2BT.checkT Γe [true, true] eTyE fvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- FT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownE_untracked : checkT Γe [false, false] eTyE fvTr = true := by rfl

set_option maxRecDepth 200000 in
/-- FT6: C2's statics on the typed term. -/
theorem fv_wfB : Tm.wfB 2 eTyE = true := rfl

set_option maxRecDepth 200000 in
theorem fv_fnOk : Tm.fnOk eTyE = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyE
#print axioms Brownfield.S2BS.fv_typedB
#print axioms Brownfield.S2BS.ctlE_untyped
#print axioms Brownfield.S2BS.ctlE_pair
#print axioms Brownfield.S2BS.ctlE_nostore
#print axioms Brownfield.S2BS.ownE_untracked
#print axioms Brownfield.S2BS.fv_wfB
#print axioms Brownfield.S2BS.fv_fnOk
