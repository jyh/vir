/-
  [row 738 1.11.0-writer stages 1+2, PREDICTIONS-HARDENED-EJ-3: DERIVED from TypedEv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer; then by hand: WT3's docstring counts the hardened loads]
  STATUS-vir row 722 cares_encode stage 1 (PREDICTIONS-CARES-ENCODE-TYPED WT1, WT3–WT6): a TypingB derivation for c-ares
  1.11.0's VULNERABLE writer's cap-var term, by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedFv's instance (tools/mk_cares_encode_typed.py), re-aimed: the same shape, len a `bits 32` word (1.12.0: `bits 64`).
-/
import Brownfield.S2B.TypedS
import Brownfield.CaresEncodeCvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_name, CAP_q0]`, both caps. -/
def Γwj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def wjArg : Atom₂ :=
  match EJ.eEj with
  | .app _ x => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 32 (the default) returns
  retval. -/
def wjTa : Ty₂ := (inferA Γwj wjArg).getD tunit
def wjTr : Ty₂ := .base (.bits .w32)

def eTyWj : Tm₂ := retypeT (wjTa, wjTr) Γwj EJ.eEj

set_option maxRecDepth 200000 in
/-- WT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyWj : lowerT eTyWj = tl_cares_encode_mcvj := rfl

set_option maxRecDepth 200000 in
/-- WT3: the derivation (its 37 loads (23 and the 14 poison statements' faulting loads at −1), six stores and the `bits 32` return included). -/
theorem wj_typedB : HasTypeB Γwj [true, true] eTyWj wjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- WT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlWj_untyped : checkT Γwj [true, true] EJ.eEj wjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- WT4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlWj_pair : checkT Γwj [true, true] eTyWj (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- WT4 (c): crc32's checker, which refuses every store, REFUSES this term (its six stores), so the store clause is
  load-bearing here (the two checkers differ in that clause only). -/
theorem ctlWj_nostore : S2BT.checkT Γwj [true, true] eTyWj wjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- WT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownWj_untracked : checkT Γwj [false, false] eTyWj wjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- WT6: C2's statics on the typed term. -/
theorem wj_wfB : Tm.wfB 2 eTyWj = true := rfl

set_option maxRecDepth 200000 in
theorem wj_fnOk : Tm.fnOk eTyWj = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyWj
#print axioms Brownfield.S2BS.wj_typedB
#print axioms Brownfield.S2BS.ctlWj_untyped
#print axioms Brownfield.S2BS.ctlWj_pair
#print axioms Brownfield.S2BS.ctlWj_nostore
#print axioms Brownfield.S2BS.ownWj_untracked
#print axioms Brownfield.S2BS.wj_wfB
#print axioms Brownfield.S2BS.wj_fnOk
