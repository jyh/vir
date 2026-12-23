/-
  STATUS-vir row 722 cares_count stage 1 (PREDICTIONS-CARES-COUNT-TYPED KT1, KT3–KT6): a TypingB derivation for c-ares
  1.11.0's cares_count cap-var term (the VULNERABLE count), by TypedS's checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedZv's instance (tools/mk_cares_count_typed.py), re-aimed: ONE cap, NO parameters, a `bits 32` result, and no store.
-/
import Brownfield.S2B.TypedS
import Brownfield.CaresCountCvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_name]`, one cap. -/
def Γk : Ctx S₂ := [tcap]

/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def kvArg : Atom₂ :=
  match KV.eKv with
  | .app _ x => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 32`: block 10 (the default) returns
  len. -/
def kvTa : Ty₂ := (inferA Γk kvArg).getD tunit
def kvTr : Ty₂ := .base (.bits .w32)

def eTyK : Tm₂ := retypeT (kvTa, kvTr) Γk KV.eKv

set_option maxRecDepth 200000 in
/-- KT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyK : lowerT eTyK = tl_cares_count_mcv := rfl

set_option maxRecDepth 200000 in
/-- KT3: the derivation (its seven loads and the `bits 32` return included). -/
theorem kv_typedB : HasTypeB Γk [true] eTyK kvTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- KT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlK_untyped : checkT Γk [true] KV.eKv kvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- KT4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlK_pair : checkT Γk [true] eTyK (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- KT4 (c): crc32's checker, which refuses every store, ACCEPTS this term: cares_count has no store, so the store
  clause is NOT load-bearing here (the two checkers differ in that clause only). -/
theorem ctlK_nostore : S2BT.checkT Γk [true] eTyK kvTr = true := by rfl

set_option maxRecDepth 200000 in
/-- KT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownK_untracked : checkT Γk [false] eTyK kvTr = true := by rfl

set_option maxRecDepth 200000 in
/-- KT6: C2's statics on the typed term. -/
theorem kv_wfB : Tm.wfB 1 eTyK = true := rfl

set_option maxRecDepth 200000 in
theorem kv_fnOk : Tm.fnOk eTyK = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyK
#print axioms Brownfield.S2BS.kv_typedB
#print axioms Brownfield.S2BS.ctlK_untyped
#print axioms Brownfield.S2BS.ctlK_pair
#print axioms Brownfield.S2BS.ctlK_nostore
#print axioms Brownfield.S2BS.ownK_untracked
#print axioms Brownfield.S2BS.kv_wfB
#print axioms Brownfield.S2BS.kv_fnOk
