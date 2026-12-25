/-
  STATUS-vir row 705 stage 1 (PREDICTIONS-SUDO-P1-TYPED TP1, TP3–TP6): a TypingB derivation for p1's cap-var term (sudo 1.9.5p1's
  VULNERABLE unescape loop over packed arguments), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every
  binder `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedUv's instance (row 586, D6), names changed by tools/mk_unesc_p1_typed.py: two `ofInt .w64` binds (size, k) before the fix,
  and a POINTER result `prod tbool tint`.
-/
import Brownfield.S2B.TypedS
import Brownfield.UnescD6P1CvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_from, CAP_user_args]`, both caps. -/
def Γp : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its two `ofInt .w64` binds (size, then k). -/
def upArg : Atom₂ :=
  match UP.eUp 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is a POINTER: block 12 (for.end, the default) returns
  `pair (bool true) (int 0)`, user_args itself, on both of its branches (p1 has no NULL return). -/
def upTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γp) upArg).getD tunit
def upTr : Ty₂ := .prod tbool tint

def eTyUp (size k : Int) : Tm₂ := retypeT (upTa, upTr) Γp (UP.eUp size k)

set_option maxRecDepth 200000 in
/-- TP1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyUp (size k : Int) : lowerT (eTyUp size k) = tl_unesc_packed_mcv size k := rfl

set_option maxRecDepth 200000 in
/-- TP3: the derivation, for every size and k (the 8 stores and the pointer return included). -/
theorem up_typedB (size k : Int) : HasTypeB Γp [true, true] (eTyUp size k) upTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TP4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlUp_untyped : checkT Γp [true, true] (UP.eUp 0 0) upTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TP4 (b): the result type is constrained: strlcpy's `bits 64` is refused. -/
theorem ctlUp_bits : checkT Γp [true, true] (eTyUp 0 0) (.base (.bits .w64)) = false := by rfl

set_option maxRecDepth 200000 in
/-- TP4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlUp_nostore : S2BT.checkT Γp [true, true] (eTyUp 0 0) upTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TP5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownUp_untracked : checkT Γp [false, false] (eTyUp 0 0) upTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TP6: C2's statics on the typed term. -/
theorem up_wfB (size k : Int) : Tm.wfB 2 (eTyUp size k) = true := rfl

set_option maxRecDepth 200000 in
theorem up_fnOk (size k : Int) : Tm.fnOk (eTyUp size k) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyUp
#print axioms Brownfield.S2BS.up_typedB
#print axioms Brownfield.S2BS.ctlUp_untyped
#print axioms Brownfield.S2BS.ctlUp_bits
#print axioms Brownfield.S2BS.ctlUp_nostore
#print axioms Brownfield.S2BS.ownUp_untracked
#print axioms Brownfield.S2BS.up_wfB
#print axioms Brownfield.S2BS.up_fnOk
