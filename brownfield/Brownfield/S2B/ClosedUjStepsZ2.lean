/-
  STATUS-vir row 1038 (PREDICTIONS-STEPS-Z-PACKED.md, Addendum 5): the premises of `unesc_x86j_steps_z` can be met where the strings are packed and from is longer
  than they are. X86WitSf's closed store with the roles exchanged: from is its 16 zero cells, user_args the 2 cells of its other region. Two empty arguments end at
  0 and 1, so k = 2, Z = 2 and Lf = 16. The same call under row 1017's theorem is beside it, so that the two bounds stand in two statements.
-/
import Brownfield.ClosedCall
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86UjStepsZT

namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.SD (Seg joinS vOfP)
open Brownfield.S2BX

/-! ### The arguments -/

theorem regionP : (RegionAt pbSc 16 gSc ∗ RegionAt p0Z 2 fnZ) σSc :=
  ⟨σBSc, σZ, disj_symm dZSc, union_comm_disj dZSc, regionBSc, regionZ⟩

theorem segP : Seg pbSc 16 gSc 0 [0, 1] :=
  ⟨by decide, by decide, by decide, fun j h0 h1 => by omega, by decide, by decide, by decide, fun j h0 h1 => by omega, trivial⟩

theorem hbyteP : ∀ j, 0 ≤ j → j < ((16 : Nat) : Int) → 0 ≤ gSc (pbSc + j) ∧ gSc (pbSc + j) ≤ 255 := fun _ _ _ => by
  show (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 255
  decide

/-! ### The code at size 2, k 2 -/

def CP : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γuj (eTyUj 2 2) []).2 (lower2T Γuj (eTyUj 2 2) []).1 base0
def PP : X86.Program := S3.lower3u ilen15 (lower2T Γuj (eTyUj 2 2) []).2 (lower2T Γuj (eTyUj 2 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesP_lt : S3.bytes CP (S3.allCode CP (lower2T Γuj (eTyUj 2 2) []).2 (lower2T Γuj (eTyUj 2 2) []).1) < 2 ^ 40 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainP : S3.needW (lower2T Γuj (eTyUj 2 2) []).1 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblP : ∀ x ∈ (lower2T Γuj (eTyUj 2 2) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubP : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CP (S3.stubHead CP)) := by decide +kernel

theorem hcanonP : ∀ a i, PP.at? a = some i → X86.canonical a = true := Brownfield.CC.canon_of_bytes bytesP_lt

/-! ### The two calls -/

/-- from is 16 cells long and holds two empty arguments in its first 2: at most 57,645 steps. -/
theorem unesc_x86j_steps_z_packed_at :
    ∃ σ' mm, mm ≤ 57645 ∧ (∃ ws m', S3.R3 CP PP laySc (.done ws, m') (X86.runP PP mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γuj (eTyUj 2 2) []).2 scaleLay σ' ujTr (valOf (vOfP (joinS pbSc gSc 0 [0, 1]) (BitVec.ofInt 64 2).toNat)) ws) :=
  unesc_x86j_steps_z p0Z pbSc 2 2 2 16 fnZ gSc [0, 1] (by decide) (by decide) (by decide) (by decide) (List.cons_ne_nil _ _) segP hbyteP σSc Store.empty
    regionP dSc wfScu plScu clScu hbRSc hsRSc (ilen := ilen15) (base := base0) (C := CP) (p := PP) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    (Nat.lt_trans bytesP_lt (by decide)) needMainP needTblP laySc_ok hcanonP retcSc stubP (cpu := cpuSc) driverCall_sc rfl hliveSc (by decide) (by decide)

/-- The same call by `unesc_x86j_steps`, in from's length: at most 329,113. -/
theorem unesc_x86j_steps_packed_at :
    ∃ σ' mm, mm ≤ 329113 ∧ (∃ ws m', S3.R3 CP PP laySc (.done ws, m') (X86.runP PP mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γuj (eTyUj 2 2) []).2 scaleLay σ' ujTr (valOf (vOfP (joinS pbSc gSc 0 [0, 1]) (BitVec.ofInt 64 2).toNat)) ws) :=
  unesc_x86j_steps p0Z pbSc 2 2 2 16 fnZ gSc [0, 1] (by decide) (by decide) (by decide) (by decide) (List.cons_ne_nil _ _) segP hbyteP σSc Store.empty
    regionP dSc wfScu plScu clScu hbRSc hsRSc (ilen := ilen15) (base := base0) (C := CP) (p := PP) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    (Nat.lt_trans bytesP_lt (by decide)) needMainP needTblP laySc_ok hcanonP retcSc stubP (cpu := cpuSc) driverCall_sc rfl hliveSc (by decide) (by decide)

end Brownfield.S2BXJ

#print axioms Brownfield.S2BXJ.unesc_x86j_steps_z_packed_at
#print axioms Brownfield.S2BXJ.unesc_x86j_steps_packed_at
