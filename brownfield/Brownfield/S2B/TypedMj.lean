/-
  [row 745 m2 stages 1-3, PREDICTIONS-HARDENED-MJ-1: DERIVED from TypedMv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 600 stage 1 (PREDICTIONS-M2-TYPED MT1, MT3–MT6): a TypingB derivation for m2's cap-var term (sudo's fixed
  unescape_one loop with its two room checks removed), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every
  binder `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedUv's instance section, re-aimed: one `ofInt .w64` bind (size) before the fix, and a POINTER result `prod tbool tint`.
-/
import Brownfield.S2B.TypedS
import Brownfield.UnescM2CvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_from, CAP_user_args]`, both caps. -/
def Γmj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its one `ofInt .w64` bind (size). -/
def mjArg : Atom₂ :=
  match MJ.eMj 0 with
  | .letOp _ _ _ (.app _ x) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is a POINTER: the default block returns
  `pair (bool true) o`, an offset into user_args. -/
def mjTa : Ty₂ := (inferA (.base (.bits .w64) :: Γmj) mjArg).getD tunit
def mjTr : Ty₂ := .prod tbool tint

def eTyMj (size : Int) : Tm₂ := retypeT (mjTa, mjTr) Γmj (MJ.eMj size)

set_option maxRecDepth 200000 in
/-- MT1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyMj (size : Int) : lowerT (eTyMj size) = tl_unesc_m2_mcvj size := rfl

set_option maxRecDepth 200000 in
/-- MT3: the derivation, for every size (the 10 stores and the pointer return included). -/
theorem mj_typedB (size : Int) : HasTypeB Γmj [true, true] (eTyMj size) mjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- MT4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlMj_untyped : checkT Γmj [true, true] (MJ.eMj 0) mjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- MT4 (b): the result type is constrained: strlcpy's `bits 64` is refused. -/
theorem ctlMj_bits : checkT Γmj [true, true] (eTyMj 0) (.base (.bits .w64)) = false := by rfl

set_option maxRecDepth 200000 in
/-- MT4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlMj_nostore : S2BT.checkT Γmj [true, true] (eTyMj 0) mjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- MT5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownMj_untracked : checkT Γmj [false, false] (eTyMj 0) mjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- MT6: C2's statics on the typed term. -/
theorem mj_wfB (size : Int) : Tm.wfB 2 (eTyMj size) = true := rfl

set_option maxRecDepth 200000 in
theorem mj_fnOk (size : Int) : Tm.fnOk (eTyMj size) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyMj
#print axioms Brownfield.S2BS.mj_typedB
#print axioms Brownfield.S2BS.ctlMj_untyped
#print axioms Brownfield.S2BS.ctlMj_bits
#print axioms Brownfield.S2BS.ctlMj_nostore
#print axioms Brownfield.S2BS.ownMj_untracked
#print axioms Brownfield.S2BS.mj_wfB
#print axioms Brownfield.S2BS.mj_fnOk
