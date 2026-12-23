-- MUTANT (row 744 step 2, GG3 red 4): X86WitLand with the u32 run at eU 6, the examples at a = 5
/-
  STATUS-vir row 744 step 2 (PREDICTIONS-HARDENED-GS-2): closed applications of the u32_add / land family (rows 517–527) at
  their existing concrete inputs, a = b = 1 for C's `&&` and a = 5 for `a + 1u`, on row 521's layout `layU` and machine
  `cpuU`. Each theorem had every x86 premise discharged already; what remained was the source run, closed here by `run₂`
  (eL 1 1 returns at step 15 with bits 1, eU 5 at step 3 with bits 6: bf-558) and `run₂_steps`. The layout map and the S2
  memory are not read by these statements' remaining premises; they are fixed to `fun _ => 0`.
  - `land_x86_run 1 1` and `land_x86_run11`, on the land run;
  - `u32_add_x86_run 5` and `u32_add_x86_concrete5` (at `cpuU`, `driverCall_u`, `rip_u`), on the u32 run.
  The red is attempts/X86WitLandMutU.lean (the u32 run at eU 6).
-/
import Brownfield.X86Land11
import Brownfield.X86LandAll

namespace Brownfield
open VIRC VIRL1 VIRL2

/-! ### the two source runs, by evaluation -/

def cWL : Config := (eL 1 1, Store.empty)
def cWU : Config := (eU 6, Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NWL : Nat := 1000

def aWL : Atom₂ := match (run₂ NWL cWL).1 with
  | .ret a => a
  | _ => .var 0

def aWU : Atom₂ := match (run₂ NWL cWU).1 with
  | .ret a => a
  | _ => .var 0

def wWL : Atom₂ := (Atom.eval aWL).getD (.var 0)
def wWU : Atom₂ := (Atom.eval aWU).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rWL_eq : run₂ NWL cWL = (.ret aWL, (run₂ NWL cWL).2) := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rWU_eq : run₂ NWL cWU = (.ret aWU, (run₂ NWL cWU).2) := rfl

theorem stepsWL : Steps₂ cWL (.ret aWL, (run₂ NWL cWL).2) := by
  have h := run₂_steps NWL cWL
  rw [rWL_eq] at h
  exact h

theorem stepsWU : Steps₂ cWU (.ret aWU, (run₂ NWL cWU).2) := by
  have h := run₂_steps NWL cWU
  rw [rWU_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evWL : Atom.eval aWL = some wWL := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evWU : Atom.eval aWU = some wWU := rfl

/-! ### the four closed applications (harness/headline_apps.py reads a library `example` that applies a listed theorem) -/

example := land_x86_run 1 1 (by decide) (by decide) (by decide) (by decide) (lay := fun _ => 0) (m := fun _ => 0)
  stepsWL evWL

example := land_x86_run11 (lay := fun _ => 0) (m := fun _ => 0) stepsWL evWL

example := u32_add_x86_run 5 (by decide) (lay := fun _ => 0) (m := fun _ => 0) stepsWU evWU

example := u32_add_x86_concrete5 (lay := fun _ => 0) (m := fun _ => 0) (s := cpuU) (driverCall_u _) rip_u stepsWU evWU

end Brownfield

#print axioms Brownfield.stepsWL
#print axioms Brownfield.stepsWU
#print axioms Brownfield.evWL
#print axioms Brownfield.evWU
