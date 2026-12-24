/-
  row 1042 (PREDICTIONS-STEPS-CARES-Z.md, the last addendum): the premises of the three c-ares step bounds in z, the length of the name that is there, can be
  met where name's buffer is longer than the name. X86WitSf's closed machine: name is its 16 zero cells (an empty name, z = 0, Ln = 16), its other region is the frame. A call with one
  capability reads the first two of that machine's four argument words, so its start state serves as it is (`driverK`). Each program's bound in Ln at the same call stands beside it.
-/
import Brownfield.ClosedCall
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86WitKj
import Brownfield.S2B.X86WitKA1j
import Brownfield.S2B.X86KjStepsZ
import Brownfield.S2B.X86KA1jStepsZ
import Brownfield.S2B.X86KvStepsZ

namespace Brownfield.S2BXK
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.S2BX
open Brownfield.CK (cntK)
open Brownfield.CRA1 (cntA1)

/-! ### The store: the 16 zero cells, and the 2 others as the frame -/

theorem uK : σBSc ⊎ σZ = σSc := (union_comm_disj dZSc).symm
theorem dK : Store.Disj σBSc σZ := disj_symm dZSc
theorem wfK : Store.WF (σBSc ⊎ σZ) := by rw [uK]; exact wfSc
theorem plK : Placed (σBSc ⊎ σZ) := by rw [uK]; exact plSc
theorem clK : CellsInR (σBSc ⊎ σZ) := by rw [uK]; exact clSc
theorem hnRK : (σBSc ⊎ σZ).R.lookup pbSc = some 16 := by rw [uK]; exact RSc_pb

/-- The call with name's capability alone, from X86WitSf's machine: its first two argument words. -/
theorem driverK : S3.DriverCall laySc [scaleLay pbSc, BitVec.ofNat 64 16] (scaleMem (σBSc ⊎ σZ)) cpuSc := by
  have h := driverCall_sc
  rw [uSc] at h
  rw [uK]
  exact ⟨h.stopped, h.r14, h.rbx, h.r12, h.rsp, h.ret, h.cb16, h.cb24, h.rep,
    fun j hj => match j, hj with
      | 0, _ => h.words 0 (by decide)
      | 1, _ => h.words 1 (by decide)
      | n + 2, hj => by simp only [List.length_cons, List.length_nil] at hj; omega,
    by decide, h.stk⟩

theorem hliveK : ∀ a, VIRBridge.Live (σBSc ⊎ σZ) scaleLay a → laySc.live a := by rw [uK, ← uSc]; exact hliveSc

theorem hbyteK : ∀ j, 0 ≤ j → j < ((16 : Nat) : Int) → 0 ≤ gSc (pbSc + j) ∧ gSc (pbSc + j) ≤ 255 := fun _ _ _ => by
  show (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 255
  decide

/-! ### The code of the count that is not hardened (the other two have their facts in X86WitKj and X86WitKA1j) -/

def CKv : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γk eTyK []).2 (lower2T Γk eTyK []).1 base0
def PKv : X86.Program := S3.lower3u ilen15 (lower2T Γk eTyK []).2 (lower2T Γk eTyK []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesKv_lt : S3.bytes CKv (S3.allCode CKv (lower2T Γk eTyK []).2 (lower2T Γk eTyK []).1) < 2 ^ 40 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainKv : S3.needW (lower2T Γk eTyK []).1 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblKv : ∀ x ∈ (lower2T Γk eTyK []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubKv : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CKv (S3.stubHead CKv)) := by decide +kernel

/-! ### The calls: each program by its bound in z, and by its bound in Ln -/

/-- c-ares's count, hardened: at most 3,680 steps. -/
theorem kj_z_short_at :
    ∃ σ' mm, mm ≤ 3680 ∧ (∃ ws m', S3.R3 CKj PKj laySc (.done ws, m') (X86.runP PKj mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γkj eTyKj []).2 scaleLay σ' kjTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK pbSc gSc 0))) : Atom₂)) ws) :=
  cares_count_x86j_steps_z pbSc 0 16 gSc (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) (by decide) hbyteK σBSc σZ regionBSc dK wfK plK clK hnRK
    (ilen := ilen15) (base := base0) (C := CKj) (p := PKj) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKj needMainKj needTblKj laySc_ok hcanonKj
    retcSc stubKj (cpu := cpuSc) driverK rfl hliveK (by decide) (by decide)

/-- The same call in the length of the buffer: at most 34,462. -/
theorem kj_short_at :
    ∃ σ' mm, mm ≤ 34462 ∧ (∃ ws m', S3.R3 CKj PKj laySc (.done ws, m') (X86.runP PKj mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γkj eTyKj []).2 scaleLay σ' kjTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK pbSc gSc 0))) : Atom₂)) ws) :=
  cares_count_x86j_steps pbSc 0 16 gSc (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) (by decide) hbyteK σBSc σZ regionBSc dK wfK plK clK hnRK
    (ilen := ilen15) (base := base0) (C := CKj) (p := PKj) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKj needMainKj needTblKj laySc_ok hcanonKj
    retcSc stubKj (cpu := cpuSc) driverK rfl hliveK (by decide) (by decide)

/-- Agent A1's count, hardened: at most 3,680 steps. -/
theorem ka1j_z_short_at :
    ∃ σ' mm, mm ≤ 3680 ∧ (∃ ws m', S3.R3 CKA1j PKA1j laySc (.done ws, m') (X86.runP PKA1j mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γka1j eTyKA1j []).2 scaleLay σ' ka1jTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntA1 pbSc gSc 0))) : Atom₂)) ws) :=
  cares_count_a1_x86j_steps_z pbSc 0 16 gSc (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) (by decide) hbyteK σBSc σZ regionBSc dK wfK plK clK hnRK
    (ilen := ilen15) (base := base0) (C := CKA1j) (p := PKA1j) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKA1j needMainKA1j needTblKA1j laySc_ok
    hcanonKA1j retcSc stubKA1j (cpu := cpuSc) driverK rfl hliveK (by decide) (by decide)

/-- The same call in the length of the buffer: at most 33,845. -/
theorem ka1j_short_at :
    ∃ σ' mm, mm ≤ 33845 ∧ (∃ ws m', S3.R3 CKA1j PKA1j laySc (.done ws, m') (X86.runP PKA1j mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γka1j eTyKA1j []).2 scaleLay σ' ka1jTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntA1 pbSc gSc 0))) : Atom₂)) ws) :=
  cares_count_a1_x86j_steps pbSc 0 16 gSc (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) (by decide) hbyteK σBSc σZ regionBSc dK wfK plK clK hnRK
    (ilen := ilen15) (base := base0) (C := CKA1j) (p := PKA1j) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKA1j needMainKA1j needTblKA1j laySc_ok
    hcanonKA1j retcSc stubKA1j (cpu := cpuSc) driverK rfl hliveK (by decide) (by decide)

/-- c-ares's count, not hardened: at most 3,338 steps. -/
theorem kv_z_short_at :
    ∃ σ' mm, mm ≤ 3338 ∧ (∃ ws m', S3.R3 CKv PKv laySc (.done ws, m') (X86.runP PKv mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γk eTyK []).2 scaleLay σ' kvTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK pbSc gSc 0))) : Atom₂)) ws) :=
  cares_count_x86_steps_z pbSc 0 16 gSc (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) (by decide) σBSc σZ regionBSc dK wfK plK clK hnRK
    (ilen := ilen15) (base := base0) (C := CKv) (p := PKv) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (Nat.lt_trans bytesKv_lt (by decide)) needMainKv
    needTblKv laySc_ok (Brownfield.CC.canon_of_bytes bytesKv_lt) retcSc stubKv (cpu := cpuSc) driverK rfl hliveK (by decide) (by decide)

/-- The same call in the length of the buffer: at most 31,555. -/
theorem kv_short_at :
    ∃ σ' mm, mm ≤ 31555 ∧ (∃ ws m', S3.R3 CKv PKv laySc (.done ws, m') (X86.runP PKv mm cpuSc) ∧
      VIRC.B.VRel (lower2T Γk eTyK []).2 scaleLay σ' kvTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK pbSc gSc 0))) : Atom₂)) ws) :=
  cares_count_x86_steps pbSc 0 16 gSc (by decide) (by decide) (by decide) (fun j h0 h1 => by omega) (by decide) σBSc σZ regionBSc dK wfK plK clK hnRK
    (ilen := ilen15) (base := base0) (C := CKv) (p := PKv) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (Nat.lt_trans bytesKv_lt (by decide)) needMainKv
    needTblKv laySc_ok (Brownfield.CC.canon_of_bytes bytesKv_lt) retcSc stubKv (cpu := cpuSc) driverK rfl hliveK (by decide) (by decide)

end Brownfield.S2BXK

#print axioms Brownfield.S2BXK.kj_z_short_at
#print axioms Brownfield.S2BXK.kj_short_at
#print axioms Brownfield.S2BXK.ka1j_z_short_at
#print axioms Brownfield.S2BXK.ka1j_short_at
#print axioms Brownfield.S2BXK.kv_z_short_at
#print axioms Brownfield.S2BXK.kv_short_at
