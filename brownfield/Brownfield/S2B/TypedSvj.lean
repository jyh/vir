/-
  [row 746 strlcpy stages 1-3, PREDICTIONS-HARDENED-LJ-1: DERIVED from TypedSv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) term]
  STATUS-vir row 585 stage 1 (PREDICTIONS-STRLCPY-TYPED TS1, TS3–TS6): a TypingB derivation for strlcpy's cap-var term, by
  TypedS's store-capable checker (TypedCv's, plus one store clause). `raiseT` annotates every binder `tunit`, so the lifted term is
  re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedCv's instance section, re-aimed.
-/
import Brownfield.S2B.TypedS
import Brownfield.StrlcpyCvjProbe

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_src, CAP_dst]`, both caps. -/
def Γsj : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under its one `ofInt .w64` bind (dsize). -/
def svjArg : Atom₂ :=
  match SVJ.eSvj 0 with
  | .letOp _ _ _ (.app _ x) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 64`: block 15 returns a `subNsw .w64` result. -/
def svjTa : Ty₂ := (inferA (.base (.bits .w64) :: Γsj) svjArg).getD tunit
def svjTr : Ty₂ := .base (.bits .w64)

def eTySj (dsize : Int) : Tm₂ := retypeT (svjTa, svjTr) Γsj (SVJ.eSvj dsize)

set_option maxRecDepth 200000 in
/-- TS1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_tySj (dsize : Int) : lowerT (eTySj dsize) = tl_strlcpy_mcvj dsize := rfl

set_option maxRecDepth 200000 in
/-- TS3: the derivation, for every dsize (the 5 stores included). -/
theorem svj_typedB (dsize : Int) : HasTypeB Γsj [true, true] (eTySj dsize) svjTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TS4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlSj_untyped : checkT Γsj [true, true] (SVJ.eSvj 0) svjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TS4 (b): the result type is constrained. -/
theorem ctlSj_tint : checkT Γsj [true, true] (eTySj 0) tint = false := by rfl

set_option maxRecDepth 200000 in
/-- TS4 (c): crc32's checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/
theorem ctlSj_nostore : S2BT.checkT Γsj [true, true] (eTySj 0) svjTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TS5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownSj_untracked : checkT Γsj [false, false] (eTySj 0) svjTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TS6: C2's statics on the typed term. -/
theorem svj_wfB (dsize : Int) : Tm.wfB 2 (eTySj dsize) = true := rfl

set_option maxRecDepth 200000 in
theorem svj_fnOk (dsize : Int) : Tm.fnOk (eTySj dsize) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tySj
#print axioms Brownfield.S2BS.svj_typedB
#print axioms Brownfield.S2BS.ctlSj_untyped
#print axioms Brownfield.S2BS.ctlSj_tint
#print axioms Brownfield.S2BS.ctlSj_nostore
#print axioms Brownfield.S2BS.ownSj_untracked
#print axioms Brownfield.S2BS.svj_wfB
#print axioms Brownfield.S2BS.svj_fnOk
