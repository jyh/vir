/-
  O95 compiler, E-C2's owed K3 re-read (STATUS-vir row 657, the 156th head, 2026-12-03). PREDICTIONS-amend-23 K3 ("the driver
  theorem names no program") was read in RESULTS-12 on `S3.driver_x86`, which is vacuous (errata/ERRATA-COMPILER.md E-C2). This
  probe prints the constants of the restated `S3.driver_x86S` (containment form, s3/S3/DriverS.lean) for k5/tools/k3_check.py,
  beside `S3.driver_x86` and a positive control that names a program. The command is k7/probes/K3DriverND2.lean's, verbatim.
  PREDICTION, before the build: saltbuild EXIT=0, 0 errors. k3_check: FALSIFIED for S3.driver_x86S and S3.driver_x86, every
  offender in S3.* or VIRBridge.* (no DEFLATE, router, K5 or K7 constant); FALSIFIED for K3S.ctlStmt (offending K3S.routerCtl).
-/
import S3.DriverS
import S3.Driver3
open Lean Elab Command

/-- Print every constant in a declaration's TYPE, one per line, tagged with the declaration. -/
elab "#k3consts " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  match env.find? n with
  | none => logError m!"no such constant {n}"
  | some ci =>
    for c in ci.type.getUsedConstants do
      logInfo m!"K3CONST {n} {c}"

namespace K3S
/-- The positive control: a constant whose name says "router", which K3's whitelist must refuse. -/
def routerCtl : Nat := 0
theorem ctlStmt : routerCtl = 0 := rfl
end K3S

#k3consts S3.driver_x86S
#k3consts S3.driver_x86
-- positive control: a statement naming a program-named constant must falsify the whitelist
#k3consts K3S.ctlStmt
