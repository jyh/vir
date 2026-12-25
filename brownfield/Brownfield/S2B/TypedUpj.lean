/-
  [row 745 p1 stages 1-3, PREDICTIONS-HARDENED-UPJ-1: DERIVED from TypedUp.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 705 stage 1 (PREDICTIONS-SUDO-P1-TYPED TP1, TP3–TP6): a TypingB derivation for p1's cap-var term (sudo 1.9.5p1's
  VULNERABLE unescape loop over packed arguments), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every
  binder `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedUv's instance (row 586, D6), names changed by tools/mk_unesc_p1_typed.py: two `ofInt .w64` binds (size, k) before the fix,
  and a POINTER result `prod tbool tint`.
-/
import Brownfield.S2B.TypedS
import Brownfield.UnescD6P1CvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_from, CAP_user_args]`, both caps. -/
def Γpj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its two `ofInt .w64` binds (size, then k). -/
def upjArg : Atom₂ :=
  match UPJ.eUpj 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is a POINTER: block 12 (for.end, the default) returns
  `pair (bool true) (int 0)`, user_args itself, on both of its branches (p1 has no NULL return). -/
def upjTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γpj) upjArg).getD tunit
def upjTr : Ty₂ := .prod tbool tint

def eTyUpj (size k : Int) : Tm₂ := retypeT (upjTa, upjTr) Γpj (UPJ.eUpj size k)

set_option maxRecDepth 200000 in
/-- TP1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyUpj (size k : Int) : lowerT (eTyUpj size k) = tl_unesc_packed_mcvj size k := rfl

set_option maxRecDepth 200000 in
/-- TP3: the derivation, for every size and k (the 8 stores and the pointer return included). -/
theorem upj_typedB (size k : Int) : HasTypeB Γpj [true, true] (eTyUpj size k) upjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TP4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlUpj_untyped : checkT Γpj [true, true] (UPJ.eUpj 0 0) upjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TP4 (b): the result type is constrained: strlcpy's `bits 64` is refused. -/
theorem ctlUpj_bits : checkT Γpj [true, true] (eTyUpj 0 0) (.base (.bits .w64)) = false := by rfl

set_option maxRecDepth 200000 in
/-- TP4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlUpj_nostore : S2BT.checkT Γpj [true, true] (eTyUpj 0 0) upjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TP5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownUpj_untracked : checkT Γpj [false, false] (eTyUpj 0 0) upjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TP6: C2's statics on the typed term. -/
theorem upj_wfB (size k : Int) : Tm.wfB 2 (eTyUpj size k) = true := rfl

set_option maxRecDepth 200000 in
theorem upj_fnOk (size k : Int) : Tm.fnOk (eTyUpj size k) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyUpj
#print axioms Brownfield.S2BS.upj_typedB
#print axioms Brownfield.S2BS.ctlUpj_untyped
#print axioms Brownfield.S2BS.ctlUpj_bits
#print axioms Brownfield.S2BS.ctlUpj_nostore
#print axioms Brownfield.S2BS.ownUpj_untracked
#print axioms Brownfield.S2BS.upj_wfB
#print axioms Brownfield.S2BS.upj_fnOk
