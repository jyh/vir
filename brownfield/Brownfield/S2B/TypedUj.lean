/-
  [row 745 D6 stages 1+2, PREDICTIONS-HARDENED-UJ-1: DERIVED from TypedUv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 586 stage 1 (PREDICTIONS-SUDO-D6-TYPED TU1, TU3–TU6): a TypingB derivation for D6's cap-var term (sudo's FIXED
  unescape loop over packed arguments), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder `tunit`,
  so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedSv's
  instance section, re-aimed: two `ofInt .w64` binds (size, k) before the fix, and a POINTER result `prod tbool tint`.
-/
import Brownfield.S2B.TypedS
import Brownfield.UnescD6CvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_from, CAP_user_args]`, both caps. -/
def Γuj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its two `ofInt .w64` binds (size, then k). -/
def ujArg : Atom₂ :=
  match UJ.eUj 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is a POINTER: block 18 returns `pair (bool false) (int 0)`
  (NULL) or `pair (bool true) o`, an offset into user_args. -/
def ujTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γuj) ujArg).getD tunit
def ujTr : Ty₂ := .prod tbool tint

def eTyUj (size k : Int) : Tm₂ := retypeT (ujTa, ujTr) Γuj (UJ.eUj size k)

set_option maxRecDepth 200000 in
/-- TU1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyUj (size k : Int) : lowerT (eTyUj size k) = tl_unesc_packed_fixed_mcvj size k := rfl

set_option maxRecDepth 200000 in
/-- TU3: the derivation, for every size and k (the 8 stores and the pointer return included). -/
theorem uj_typedB (size k : Int) : HasTypeB Γuj [true, true] (eTyUj size k) ujTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TU4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlUj_untyped : checkT Γuj [true, true] (UJ.eUj 0 0) ujTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TU4 (b): the result type is constrained: strlcpy's `bits 64` is refused. -/
theorem ctlUj_bits : checkT Γuj [true, true] (eTyUj 0 0) (.base (.bits .w64)) = false := by rfl

set_option maxRecDepth 200000 in
/-- TU4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlUj_nostore : S2BT.checkT Γuj [true, true] (eTyUj 0 0) ujTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TU5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownUj_untracked : checkT Γuj [false, false] (eTyUj 0 0) ujTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TU6: C2's statics on the typed term. -/
theorem uj_wfB (size k : Int) : Tm.wfB 2 (eTyUj size k) = true := rfl

set_option maxRecDepth 200000 in
theorem uj_fnOk (size k : Int) : Tm.fnOk (eTyUj size k) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyUj
#print axioms Brownfield.S2BS.uj_typedB
#print axioms Brownfield.S2BS.ctlUj_untyped
#print axioms Brownfield.S2BS.ctlUj_bits
#print axioms Brownfield.S2BS.ctlUj_nostore
#print axioms Brownfield.S2BS.ownUj_untracked
#print axioms Brownfield.S2BS.uj_wfB
#print axioms Brownfield.S2BS.uj_fnOk
