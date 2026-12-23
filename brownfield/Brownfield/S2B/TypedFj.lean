/-
  [row 738 fixed-writer stages 1+2, PREDICTIONS-HARDENED-FJ-4: DERIVED from TypedFv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer; then by hand: FT3's docstring counts the hardened loads]
  STATUS-vir row 722 cares_encode_fixed stage 1 (PREDICTIONS-CARES-ENCODE-FIXED-TYPED FT1, FT3–FT6): a TypingB derivation for
  c-ares 1.12.0's writer's cap-var term, by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedKv's instance (tools/mk_cares_encode_fixed_typed.py), re-aimed: TWO caps, NO parameters, a `bits 32` result, six stores.
-/
import Brownfield.S2B.TypedS
import Brownfield.CaresEncodeFixedCvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_name, CAP_q0]`, both caps. -/
def Γfj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def fjArg : Atom₂ :=
  match FJ.eFj with
  | .app _ x => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 32 (the default) returns
  retval. -/
def fjTa : Ty₂ := (inferA Γfj fjArg).getD tunit
def fjTr : Ty₂ := .base (.bits .w32)

def eTyFj : Tm₂ := retypeT (fjTa, fjTr) Γfj FJ.eFj

set_option maxRecDepth 200000 in
/-- FT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyFj : lowerT eTyFj = tl_cares_encode_fixed_mcvj := rfl

set_option maxRecDepth 200000 in
/-- FT3: the derivation (its 37 loads (23 and the 14 poison statements' faulting loads at −1), six stores and the `bits 32` return included). -/
theorem fj_typedB : HasTypeB Γfj [true, true] eTyFj fjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- FT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlFj_untyped : checkT Γfj [true, true] FJ.eFj fjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- FT4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlFj_pair : checkT Γfj [true, true] eTyFj (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- FT4 (c): crc32's checker, which refuses every store, REFUSES this term (its six stores), so the store clause is
  load-bearing here (the two checkers differ in that clause only). -/
theorem ctlFj_nostore : S2BT.checkT Γfj [true, true] eTyFj fjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- FT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownFj_untracked : checkT Γfj [false, false] eTyFj fjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- FT6: C2's statics on the typed term. -/
theorem fj_wfB : Tm.wfB 2 eTyFj = true := rfl

set_option maxRecDepth 200000 in
theorem fj_fnOk : Tm.fnOk eTyFj = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyFj
#print axioms Brownfield.S2BS.fj_typedB
#print axioms Brownfield.S2BS.ctlFj_untyped
#print axioms Brownfield.S2BS.ctlFj_pair
#print axioms Brownfield.S2BS.ctlFj_nostore
#print axioms Brownfield.S2BS.ownFj_untracked
#print axioms Brownfield.S2BS.fj_wfB
#print axioms Brownfield.S2BS.fj_fnOk
