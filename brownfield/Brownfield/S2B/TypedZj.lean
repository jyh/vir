/-
  [row 734 stages 1+2, PREDICTIONS-HARDENED-ZV-1: DERIVED from TypedZv.lean by exact renames for the HARDENED (`--poison-join`) term]
  STATUS-vir row 722 stage 1 (PREDICTIONS-CARES-SIZE-TYPED ZT1, ZT3–ZT6): a TypingB derivation for c-ares 1.12.0's
  cares_size_fixed cap-var term, by TypedS's checker, reused unchanged. `raiseT` annotates every binder `tunit`, so the lifted term
  is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedAv's instance
  (tools/mk_cares_size_typed.py), re-aimed: ONE cap, NO parameters (nothing is bound before the fix), a `bits 64` result, and no
  store.
-/
import Brownfield.S2B.TypedS
import Brownfield.CaresSizeCvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_name]`, one cap. -/
def Γzj : Ctx S₂ := [tcap]

/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def zjArg : Atom₂ :=
  match ZJ.eZj with
  | .app _ x => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 64`: block 3 (the default) returns
  `n + 2`. -/
def zjTa : Ty₂ := (inferA Γzj zjArg).getD tunit
def zjTr : Ty₂ := .base (.bits .w64)

def eTyJ : Tm₂ := retypeT (zjTa, zjTr) Γzj ZJ.eZj

set_option maxRecDepth 200000 in
/-- ZT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyZj : lowerT eTyJ = tl_cares_size_fixed_mcvj := rfl

set_option maxRecDepth 200000 in
/-- ZT3: the derivation (its one load and the `bits 64` return included). -/
theorem zj_typedB : HasTypeB Γzj [true] eTyJ zjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- ZT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlZj_untyped : checkT Γzj [true] ZJ.eZj zjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- ZT4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlZj_pair : checkT Γzj [true] eTyJ (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- ZT4 (c): crc32's checker, which refuses every store, ACCEPTS this term: cares_size_fixed has no store, so the store
  clause is NOT load-bearing here (the two checkers differ in that clause only). -/
theorem ctlZj_nostore : S2BT.checkT Γzj [true] eTyJ zjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- ZT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownZj_untracked : checkT Γzj [false] eTyJ zjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- ZT6: C2's statics on the typed term. -/
theorem zj_wfB : Tm.wfB 1 eTyJ = true := rfl

set_option maxRecDepth 200000 in
theorem zj_fnOk : Tm.fnOk eTyJ = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyZj
#print axioms Brownfield.S2BS.zj_typedB
#print axioms Brownfield.S2BS.ctlZj_untyped
#print axioms Brownfield.S2BS.ctlZj_pair
#print axioms Brownfield.S2BS.ctlZj_nostore
#print axioms Brownfield.S2BS.ownZj_untracked
#print axioms Brownfield.S2BS.zj_wfB
#print axioms Brownfield.S2BS.zj_fnOk
