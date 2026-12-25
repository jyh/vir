/-
  row 1041 (PREDICTIONS-STEPS-STRLCPY-Z.md, the last addendum): the premises of `strlcpy_x86_steps_z` can be met where src's buffer is longer than its
  string. X86WitSf's closed store with the roles exchanged: src is its 16 zero cells (an empty string, L = 0, Ls = 16), dst the 2 cells of its other region,
  dsize 2. The same call under row 1009's theorem is beside it, so that the two bounds stand in two statements.
-/
import Brownfield.ClosedCall
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86SvStepsZ

namespace Brownfield.S2BXS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.S2BX

theorem regionP : (RegionAt pbSc 16 gSc ∗ RegionAt p0Z 2 fnZ) σSc :=
  ⟨σBSc, σZ, disj_symm dZSc, union_comm_disj dZSc, regionBSc, regionZ⟩

/-! ### The code at dsize 2 -/

def CP : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γs (eTyS 2) []).2 (lower2T Γs (eTyS 2) []).1 base0
def PP : X86.Program := S3.lower3u ilen15 (lower2T Γs (eTyS 2) []).2 (lower2T Γs (eTyS 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesP_lt : S3.bytes CP (S3.allCode CP (lower2T Γs (eTyS 2) []).2 (lower2T Γs (eTyS 2) []).1) < 2 ^ 40 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainP : S3.needW (lower2T Γs (eTyS 2) []).1 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblP : ∀ x ∈ (lower2T Γs (eTyS 2) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubP : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CP (S3.stubHead CP)) := by decide +kernel

theorem hcanonP : ∀ a i, PP.at? a = some i → X86.canonical a = true := Brownfield.CC.canon_of_bytes bytesP_lt

/-! ### The two calls -/

/-- An empty string in a buffer of 16, dsize 2: at most 15,902 steps. -/
theorem strlcpy_x86_steps_z_short_at :
    ∃ σ' mm, mm ≤ 15902 ∧ (∃ ws m', S3.R3 CP PP laySc (.done ws, m') (X86.runP PP mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γs (eTyS 2) []).2 scaleLay σ' svTr (valOf (.const (.bits .w64 (BitVec.ofInt 64 0)) : Atom₂)) ws) :=
  strlcpy_x86_steps_z p0Z pbSc 2 16 2 gSc fnZ 0 (by decide) (by decide) (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) σSc Store.empty
    regionP dSc wfScu plScu clScu hbRSc hsRSc (ilen := ilen15) (base := base0) (C := CP) (p := PP) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    (Nat.lt_trans bytesP_lt (by decide)) needMainP needTblP laySc_ok hcanonP retcSc stubP (cpu := cpuSc) driverCall_sc rfl hliveSc (by decide) (by decide)

/-- The same call by `strlcpy_x86_steps`, in the length of src's buffer: at most 68,675. -/
theorem strlcpy_x86_steps_short_at :
    ∃ σ' mm, mm ≤ 68675 ∧ (∃ ws m', S3.R3 CP PP laySc (.done ws, m') (X86.runP PP mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γs (eTyS 2) []).2 scaleLay σ' svTr (valOf (.const (.bits .w64 (BitVec.ofInt 64 0)) : Atom₂)) ws) :=
  strlcpy_x86_steps p0Z pbSc 2 16 2 gSc fnZ 0 (by decide) (by decide) (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) σSc Store.empty
    regionP dSc wfScu plScu clScu hbRSc hsRSc (ilen := ilen15) (base := base0) (C := CP) (p := PP) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    (Nat.lt_trans bytesP_lt (by decide)) needMainP needTblP laySc_ok hcanonP retcSc stubP (cpu := cpuSc) driverCall_sc rfl hliveSc (by decide) (by decide)

end Brownfield.S2BXS

#print axioms Brownfield.S2BXS.strlcpy_x86_steps_z_short_at
#print axioms Brownfield.S2BXS.strlcpy_x86_steps_short_at
