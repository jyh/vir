import Brownfield.S2B.InstCv
import Brownfield.S3T.Proved
/-!
STATUS-vir row 580a, PREDICTIONS-S2B-REPOINT R2–R4: stages 1–4 re-pointed to the THIN chain, beside S3's B variants, in ONE file.
The import header elaborates only if nothing is declared twice: crc32_cv_compiled and S3.B.compile_x86_proved in one environment.
- ORIG = the dependent constants of the five ORIGINAL VIRC modules (attempts/ThinCensus.lean's closure, same seeds).
- For every constant the re-pointed modules declare: `RP <name> leak=<n>` (R4: leak=0 on every line). The modules are the
  population tools/mk_repoint_thin.py --plan prints (8; R1 checks the count).
- PLANT: a definition in this file whose value uses VIRC.VRel (the leak count must be ≥ 1).
- CV: which VRel crc32_cv_compiled's statement uses.
-/
open Lean

def rSeeds : Array Name :=
  #[`VIRL2.HasType₂, `VIRL2.HasTypeA₂, `VIRL2.HasTypeL₂, `VIRC.inferA_sound, `VIRC.inferT_sound]
def rVirc : Array Name := #[`VIRC.Sim2, `VIRC.S2, `VIRC.NoOvf, `VIRC.Compose, `VIRC.NoOvfSrc]
def rPop : Array Name := #[`Brownfield.S2B.EnvCv, `Brownfield.S2B.InstCv, `Brownfield.S2B.SrcCv, `Brownfield.S2B.SrcR,
  `Brownfield.S2B.SrcTransfer, `Brownfield.S2B.SrcTyped, `Brownfield.S2B.StaticsCv, `Brownfield.S2B.TransferCv]

def rUses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.ctors.foldl (init := v.type.getUsedConstants) fun acc k =>
      match env.find? k with
      | some ci => acc ++ ci.type.getUsedConstants
      | none => acc
  | some ci => ci.type.getUsedConstants
  | none => #[]

def rConsts (env : Environment) (ms : Array Name) : CoreM (Array Name) := do
  let mut cs := #[]
  for m in ms do
    match env.getModuleIdx? m with
    | some i => cs := cs ++ env.header.moduleData[i.toNat]!.constNames
    | none => throwError "module {m} is not imported"
  return cs

noncomputable def rPlant := @VIRC.VRel

#eval show CoreM Unit from do
  let env ← getEnv
  let orig ← rConsts env rVirc
  let mut dep : NameSet := rSeeds.foldl (init := {}) fun acc n => acc.insert n
  let mut changed := true
  while changed do
    changed := false
    for c in orig do
      if !dep.contains c && (rUses env c).any dep.contains then
        dep := dep.insert c
        changed := true
  let pop ← rConsts env rPop
  let mut leaks := 0
  for c in pop do
    let l := ((rUses env c).filter dep.contains).size
    leaks := leaks + l
    IO.println s!"RP {c} leak={l}"
  IO.println s!"RCOUNT modules={rPop.size} constants={pop.size} leaks={leaks}"
  IO.println s!"PLANT rPlant leak={((rUses env `rPlant).filter dep.contains).size}"
  match env.find? `Brownfield.S2BI.crc32_cv_compiled with
  | some ci =>
    let us := ci.type.getUsedConstants
    IO.println s!"CV B.VRel={us.contains `VIRC.B.VRel} VRel={us.contains `VIRC.VRel}"
  | none => IO.println "CV absent"

#check @S3.B.compile_x86_proved
#print axioms Brownfield.S2BI.crc32_cv_compiled
