/-
  STATUS-vir row 722 cares_encode stage 1 (PREDICTIONS-CARES-ENCODE-TYPED WT1, WT3–WT6): a TypingB derivation for c-ares
  1.11.0's VULNERABLE writer's cap-var term, by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedFv's instance (tools/mk_cares_encode_typed.py), re-aimed: the same shape, len a `bits 32` word (1.12.0: `bits 64`).
-/
import Brownfield.S2B.TypedS
import Brownfield.CaresEncodeCvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_name, CAP_q0]`, both caps. -/
def Γw : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def wvArg : Atom₂ :=
  match EV.eEv with
  | .app _ x => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 32 (the default) returns
  retval. -/
def wvTa : Ty₂ := (inferA Γw wvArg).getD tunit
def wvTr : Ty₂ := .base (.bits .w32)

def eTyW : Tm₂ := retypeT (wvTa, wvTr) Γw EV.eEv

set_option maxRecDepth 200000 in
/-- WT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyW : lowerT eTyW = tl_cares_encode_mcv := rfl

set_option maxRecDepth 200000 in
/-- WT3: the derivation (its 23 loads, six stores and the `bits 32` return included). -/
theorem wv_typedB : HasTypeB Γw [true, true] eTyW wvTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- WT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlW_untyped : checkT Γw [true, true] EV.eEv wvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- WT4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlW_pair : checkT Γw [true, true] eTyW (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- WT4 (c): crc32's checker, which refuses every store, REFUSES this term (its six stores), so the store clause is
  load-bearing here (the two checkers differ in that clause only). -/
theorem ctlW_nostore : S2BT.checkT Γw [true, true] eTyW wvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- WT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownW_untracked : checkT Γw [false, false] eTyW wvTr = true := by rfl

set_option maxRecDepth 200000 in
/-- WT6: C2's statics on the typed term. -/
theorem wv_wfB : Tm.wfB 2 eTyW = true := rfl

set_option maxRecDepth 200000 in
theorem wv_fnOk : Tm.fnOk eTyW = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyW
#print axioms Brownfield.S2BS.wv_typedB
#print axioms Brownfield.S2BS.ctlW_untyped
#print axioms Brownfield.S2BS.ctlW_pair
#print axioms Brownfield.S2BS.ctlW_nostore
#print axioms Brownfield.S2BS.ownW_untracked
#print axioms Brownfield.S2BS.wv_wfB
#print axioms Brownfield.S2BS.wv_fnOk
