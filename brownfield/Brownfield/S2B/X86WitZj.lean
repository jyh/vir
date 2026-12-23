/-
  STATUS-vir row 734 stage 4b (PREDICTIONS-HARDENED-ZV-4): a CLOSED witness of the HARDENED `cares_size_x86j_value` (T's
  `--poison-join` term) at the name "a", GENERATED from X86WitZv.lean's W4 and W6 under token-boundary renames. Reused from
  X86WitZv (imported): the store σZ, layZ, cpuZ, driverCall_z, hliveZ and the source facts. New: the code facts and the source run
  for `eTyJ`, and `hbyteZ` (the name's two cells, 97 and 0, are bytes).
-/
import Brownfield.S2B.X86WitZv
import Brownfield.S2B.X86Zj

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)

/-- The byte premise at "a": the region's two cells are 97 and 0. -/
theorem hbyteZ : ∀ j, 0 ≤ j → j < ((2 : Nat) : Int) → 0 ≤ fnZ (p0Z + j) ∧ fnZ (p0Z + j) ≤ 255 := fun j h0 h1 => by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> decide

/-! ### W4: the code facts for eTyJ at ilen15 and base0 (they do not read the input) -/

def CZj : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1 base0
def PZj : X86.Program := S3.lower3u ilen15 (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesZj_lt : S3.bytes CZj (S3.allCode CZj (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1) < 2 ^ 40 := by
  decide

theorem hbytesZj : S3.bytes CZj (S3.allCode CZj (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesZj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainZj : S3.needW (lower2T Γzj eTyJ []).1 ≤ layZ.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblZj : ∀ x ∈ (lower2T Γzj eTyJ []).2, S3.needW x.2 ≤ layZ.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubZj : layZ.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CZj (S3.stubHead CZj)) := by decide

theorem hcanonZj : ∀ x i, PZj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CZj base0 (S3.allCode CZj (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesZj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem retcZj : X86.canonical layZ.ret0 = true := by decide

/-! ### the hardened theorem at every x86 premise, then at the finishing run -/

def cares_size_x86j_runZ := cares_size_x86j_value p0Z 1 2 fnZ hz0Z hzLZ hzeroZ hnzZ hz63Z hbyteZ σZ Store.empty regionZ dZ wfZu plZu
  clZu hnRZ (ilen := ilen15) (base := base0) (C := CZj) (p := PZj) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesZj
  needMainZj needTblZj layZ_ok hcanonZj retcZj stubZj (cpu := cpuZ) driverCall_z rfl hliveZ

def cZj : Config := (instL 0 [.const (.cap p0Z)] eTyJ, σZ ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NZj : Nat := 1000

def aZj : Atom₂ := match (run₂ NZj cZj).1 with
  | .ret a => a
  | _ => .var 0

def wZj : Atom₂ := (Atom.eval aZj).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rZj_eq : run₂ NZj cZj = (.ret aZj, (run₂ NZj cZj).2) := rfl

theorem stepsZj : Steps₂ cZj (.ret aZj, (run₂ NZj cZj).2) := by
  have h := run₂_steps NZj cZj
  rw [rZj_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evZj : Atom.eval aZj = some wZj := rfl

/-- **cares_size_x86j_closedZ.** No hypothesis is left. -/
def cares_size_x86j_closedZ := cares_size_x86j_runZ aZj (run₂ NZj cZj).2 wZj stepsZj evZj

/-- The ground: `cares_size_x86j_value` itself at every closed argument. -/
example := cares_size_x86j_value p0Z 1 2 fnZ hz0Z hzLZ hzeroZ hnzZ hz63Z hbyteZ σZ Store.empty regionZ dZ wfZu plZu
  clZu hnRZ (ilen := ilen15) (base := base0) (C := CZj) (p := PZj) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesZj
  needMainZj needTblZj layZ_ok hcanonZj retcZj stubZj (cpu := cpuZ) driverCall_z rfl hliveZ aZj (run₂ NZj cZj).2 wZj stepsZj evZj

end Brownfield.S2BX

#check @Brownfield.S2BX.cares_size_x86j_closedZ
#print axioms Brownfield.S2BX.hbyteZ
#print axioms Brownfield.S2BX.cares_size_x86j_runZ
#print axioms Brownfield.S2BX.cares_size_x86j_closedZ
