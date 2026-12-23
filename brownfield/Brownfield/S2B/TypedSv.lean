/-
  STATUS-vir row 585 stage 1 (PREDICTIONS-STRLCPY-TYPED TS1, TS3–TS6): a TypingB derivation for strlcpy's cap-var term, by
  TypedS's store-capable checker (TypedCv's, plus one store clause). `raiseT` annotates every binder `tunit`, so the lifted term is
  re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedCv's instance section, re-aimed.
-/
import Brownfield.S2B.TypedS
import Brownfield.StrlcpyCvProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_src, CAP_dst]`, both caps. -/
def Γs : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its one `ofInt .w64` bind (dsize). -/
def svArg : Atom₂ :=
  match SV.eSv 0 with
  | .letOp _ _ _ (.app _ x) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 64`: block 15 returns a `subNsw .w64` result. -/
def svTa : Ty₂ := (inferA (.base (.bits .w64) :: Γs) svArg).getD tunit
def svTr : Ty₂ := .base (.bits .w64)

def eTyS (dsize : Int) : Tm₂ := retypeT (svTa, svTr) Γs (SV.eSv dsize)

set_option maxRecDepth 200000 in
/-- TS1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tyS (dsize : Int) : lowerT (eTyS dsize) = tl_strlcpy_mcv dsize := rfl

set_option maxRecDepth 200000 in
/-- TS3: the derivation, for every dsize (the 5 stores included). -/
theorem sv_typedB (dsize : Int) : HasTypeB Γs [true, true] (eTyS dsize) svTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TS4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlS_untyped : checkT Γs [true, true] (SV.eSv 0) svTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TS4 (b): the result type is constrained. -/
theorem ctlS_tint : checkT Γs [true, true] (eTyS 0) tint = false := by rfl

set_option maxRecDepth 200000 in
/-- TS4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlS_nostore : S2BT.checkT Γs [true, true] (eTyS 0) svTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TS5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownS_untracked : checkT Γs [false, false] (eTyS 0) svTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TS6: C2's statics on the typed term. -/
theorem sv_wfB (dsize : Int) : Tm.wfB 2 (eTyS dsize) = true := rfl

set_option maxRecDepth 200000 in
theorem sv_fnOk (dsize : Int) : Tm.fnOk (eTyS dsize) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyS
#print axioms Brownfield.S2BS.sv_typedB
#print axioms Brownfield.S2BS.ctlS_untyped
#print axioms Brownfield.S2BS.ctlS_tint
#print axioms Brownfield.S2BS.ctlS_nostore
#print axioms Brownfield.S2BS.ownS_untracked
#print axioms Brownfield.S2BS.sv_wfB
#print axioms Brownfield.S2BS.sv_fnOk
