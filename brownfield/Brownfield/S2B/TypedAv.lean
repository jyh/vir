/-
  STATUS-vir row 588 stage 1 (PREDICTIONS-ADLER-TYPED TA1, TA3–TA6): a TypingB derivation for adler32_z's cap-var term, by
  TypedS's checker, reused unchanged. `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated by TypedCv's
  `retypeT` first; the checker then types it by kernel evaluation. TypedUv's instance section (tools/mk_typed_av.py), re-aimed: ONE
  cap, two `ofInt .w64` binds (adler, len) before the fix, a `bits 64` result, and no store.
-/
import Brownfield.S2B.TypedS
import Brownfield.AdlerCvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_buf]`, one cap. -/
def Γa : Ctx S₂ := [tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its two `ofInt .w64` binds (adler, then len). -/
def avArg : Atom₂ :=
  match AV.eAv 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 64`: block 30 returns the retval
  slot. -/
def avTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γa) avArg).getD tunit
def avTr : Ty₂ := .base (.bits .w64)

def eTyA (adler len : Int) : Tm₂ := retypeT (avTa, avTr) Γa (AV.eAv adler len)

set_option maxRecDepth 200000 in
/-- TA1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyA (adler len : Int) : lowerT (eTyA adler len) = tl_adler_cv adler len := rfl

set_option maxRecDepth 200000 in
/-- TA3: the derivation, for every adler and len (the 35 loads and the `bits 64` return included). -/
theorem av_typedB (adler len : Int) : HasTypeB Γa [true] (eTyA adler len) avTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TA4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlA_untyped : checkT Γa [true] (AV.eAv 0 0) avTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TA4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlA_pair : checkT Γa [true] (eTyA 0 0) (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- TA4 (c): crc32's checker, which refuses every store, ACCEPTS this term: adler has no store, so the store clause is NOT
  load-bearing here (the two checkers differ in that clause only). -/
theorem ctlA_nostore : S2BT.checkT Γa [true] (eTyA 0 0) avTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TA5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownA_untracked : checkT Γa [false] (eTyA 0 0) avTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TA6: C2's statics on the typed term. -/
theorem av_wfB (adler len : Int) : Tm.wfB 1 (eTyA adler len) = true := rfl

set_option maxRecDepth 200000 in
theorem av_fnOk (adler len : Int) : Tm.fnOk (eTyA adler len) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyA
#print axioms Brownfield.S2BS.av_typedB
#print axioms Brownfield.S2BS.ctlA_untyped
#print axioms Brownfield.S2BS.ctlA_pair
#print axioms Brownfield.S2BS.ctlA_nostore
#print axioms Brownfield.S2BS.ownA_untracked
#print axioms Brownfield.S2BS.av_wfB
#print axioms Brownfield.S2BS.av_fnOk
