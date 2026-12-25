/-
  [row 735 stages 1+2, PREDICTIONS-HARDENED-KJ-1: DERIVED from TypedKv.lean by ordered renames for the HARDENED (`--poison-join`) count; then by hand: KT3's docstring counts the hardened loads]
  STATUS-vir row 722 cares_count stage 1 (PREDICTIONS-CARES-COUNT-TYPED KT1, KT3–KT6): a TypingB derivation for c-ares
  1.11.0's cares_count cap-var term (the VULNERABLE count), by TypedS's checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedZv's instance (tools/mk_cares_count_typed.py), re-aimed: ONE cap, NO parameters, a `bits 32` result, and no store.
-/
import Brownfield.S2B.TypedS
import Brownfield.CaresCountCvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_name]`, one cap. -/
def Γkj : Ctx S₂ := [tcap]

/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def kjArg : Atom₂ :=
  match KJ.eKj with
  | .app _ x => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 10 (the default) returns
  len. -/
def kjTa : Ty₂ := (inferA Γkj kjArg).getD tunit
def kjTr : Ty₂ := .base (.bits .w32)

def eTyKj : Tm₂ := retypeT (kjTa, kjTr) Γkj KJ.eKj

set_option maxRecDepth 200000 in
/-- KT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyKj : lowerT eTyKj = tl_cares_count_mcvj := rfl

set_option maxRecDepth 200000 in
/-- KT3: the derivation (its twelve loads, seven plus the five poison statements' faulting loads at −1, and the `bits 32` return
  included). -/
theorem kj_typedB : HasTypeB Γkj [true] eTyKj kjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- KT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlKj_untyped : checkT Γkj [true] KJ.eKj kjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- KT4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlKj_pair : checkT Γkj [true] eTyKj (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- KT4 (c): crc32's checker, which refuses every store, ACCEPTS this term: cares_count has no store, so the store
  clause is NOT load-bearing here (the two checkers differ in that clause only). -/
theorem ctlKj_nostore : S2BT.checkT Γkj [true] eTyKj kjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- KT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownKj_untracked : checkT Γkj [false] eTyKj kjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- KT6: C2's statics on the typed term. -/
theorem kj_wfB : Tm.wfB 1 eTyKj = true := rfl

set_option maxRecDepth 200000 in
theorem kj_fnOk : Tm.fnOk eTyKj = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyKj
#print axioms Brownfield.S2BS.kj_typedB
#print axioms Brownfield.S2BS.ctlKj_untyped
#print axioms Brownfield.S2BS.ctlKj_pair
#print axioms Brownfield.S2BS.ctlKj_nostore
#print axioms Brownfield.S2BS.ownKj_untracked
#print axioms Brownfield.S2BS.kj_wfB
#print axioms Brownfield.S2BS.kj_fnOk
