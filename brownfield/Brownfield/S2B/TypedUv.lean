/-
  STATUS-vir row 586 stage 1 (PREDICTIONS-SUDO-D6-TYPED TU1, TU3–TU6): a TypingB derivation for D6's cap-var term (sudo's FIXED
  unescape loop over packed arguments), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder `tunit`,
  so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedSv's
  instance section, re-aimed: two `ofInt .w64` binds (size, k) before the fix, and a POINTER result `prod tbool tint`.
-/
import Brownfield.S2B.TypedS
import Brownfield.UnescD6CvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_from, CAP_user_args]`, both caps. -/
def Γu : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its two `ofInt .w64` binds (size, then k). -/
def uvArg : Atom₂ :=
  match UV.eUv 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is a POINTER: block 18 returns `pair (bool false) (int 0)`
  (NULL) or `pair (bool true) o`, an offset into user_args. -/
def uvTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γu) uvArg).getD tunit
def uvTr : Ty₂ := .prod tbool tint

def eTyU (size k : Int) : Tm₂ := retypeT (uvTa, uvTr) Γu (UV.eUv size k)

set_option maxRecDepth 200000 in
/-- TU1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyU (size k : Int) : lowerT (eTyU size k) = tl_unesc_packed_fixed_mcv size k := rfl

set_option maxRecDepth 200000 in
/-- TU3: the derivation, for every size and k (the 8 stores and the pointer return included). -/
theorem uv_typedB (size k : Int) : HasTypeB Γu [true, true] (eTyU size k) uvTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TU4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlU_untyped : checkT Γu [true, true] (UV.eUv 0 0) uvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TU4 (b): the result type is constrained: strlcpy's `bits 64` is refused. -/
theorem ctlU_bits : checkT Γu [true, true] (eTyU 0 0) (.base (.bits .w64)) = false := by rfl

set_option maxRecDepth 200000 in
/-- TU4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlU_nostore : S2BT.checkT Γu [true, true] (eTyU 0 0) uvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TU5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownU_untracked : checkT Γu [false, false] (eTyU 0 0) uvTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TU6: C2's statics on the typed term. -/
theorem uv_wfB (size k : Int) : Tm.wfB 2 (eTyU size k) = true := rfl

set_option maxRecDepth 200000 in
theorem uv_fnOk (size k : Int) : Tm.fnOk (eTyU size k) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyU
#print axioms Brownfield.S2BS.uv_typedB
#print axioms Brownfield.S2BS.ctlU_untyped
#print axioms Brownfield.S2BS.ctlU_bits
#print axioms Brownfield.S2BS.ctlU_nostore
#print axioms Brownfield.S2BS.ownU_untracked
#print axioms Brownfield.S2BS.uv_wfB
#print axioms Brownfield.S2BS.uv_fnOk
