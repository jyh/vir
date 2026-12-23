/-
  [row 748 adler stages 1-3, PREDICTIONS-HARDENED-AJ-1: DERIVED from TypedAv.lean by token renames for the HARDENED (`--cap-var --poison-join`) term]
  STATUS-vir row 588 stage 1 (PREDICTIONS-ADLER-TYPED TA1, TA3–TA6): a TypingB derivation for adler32_z's cap-var term, by
  TypedS's checker, reused unchanged. `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated by TypedCv's
  `retypeT` first; the checker then types it by kernel evaluation. TypedUv's instance section (tools/mk_typed_av.py), re-aimed: ONE
  cap, two `ofInt .w64` binds (adler, len) before the fix, a `bits 64` result, and no store.
-/
import Brownfield.S2B.TypedS
import Brownfield.AdlerCvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_buf]`, one cap. -/
def Γaj : Ctx S₂ := [tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its two `ofInt .w64` binds (adler, then len). -/
def avjArg : Atom₂ :=
  match AVJ.eAvj 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 64`: block 30 returns the retval
  slot. -/
def avjTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γaj) avjArg).getD tunit
def avjTr : Ty₂ := .base (.bits .w64)

def eTyAj (adler len : Int) : Tm₂ := retypeT (avjTa, avjTr) Γaj (AVJ.eAvj adler len)

set_option maxRecDepth 200000 in
/-- TA1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyAj (adler len : Int) : lowerT (eTyAj adler len) = tl_adler_cvj adler len := rfl

set_option maxRecDepth 200000 in
/-- TA3: the derivation, for every adler and len (the 35 loads and the `bits 64` return included). -/
theorem avj_typedB (adler len : Int) : HasTypeB Γaj [true] (eTyAj adler len) avjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TA4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlAj_untyped : checkT Γaj [true] (AVJ.eAvj 0 0) avjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TA4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlAj_pair : checkT Γaj [true] (eTyAj 0 0) (.prod tbool tint) = false := by rfl

set_option maxRecDepth 200000 in
/-- TA4 (c): crc32's checker, which refuses every store, ACCEPTS this term: adler has no store, so the store clause is NOT
  load-bearing here (the two checkers differ in that clause only). -/
theorem ctlAj_nostore : S2BT.checkT Γaj [true] (eTyAj 0 0) avjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TA5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownAj_untracked : checkT Γaj [false] (eTyAj 0 0) avjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TA6: C2's statics on the typed term. -/
theorem avj_wfB (adler len : Int) : Tm.wfB 1 (eTyAj adler len) = true := rfl

set_option maxRecDepth 200000 in
theorem avj_fnOk (adler len : Int) : Tm.fnOk (eTyAj adler len) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyAj
#print axioms Brownfield.S2BS.avj_typedB
#print axioms Brownfield.S2BS.ctlAj_untyped
#print axioms Brownfield.S2BS.ctlAj_pair
#print axioms Brownfield.S2BS.ctlAj_nostore
#print axioms Brownfield.S2BS.ownAj_untracked
#print axioms Brownfield.S2BS.avj_wfB
#print axioms Brownfield.S2BS.avj_fnOk
