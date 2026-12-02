import Brownfield.S3T.Proved
/-!
STATUS-vir row 579, a check on X3's INSTRUMENT (not a prediction): bf-249's probe read `orig-dependent=149` over the five VIRC
originals PLUS every S3 module, below bf-247's 154 over the five alone. A closure over a larger set cannot be smaller, so one
of the two enumerations is wrong. This file enumerates both ways, in bf-249's own environment:
- POS: by position in `env.header.moduleNames` (S3TProbe.lean's xConsts);
- IDX: by `env.getModuleIdx?` (ThinProbe.lean's probeModConsts, bf-247).
It prints the module-index agreement, the closure size under each, and X3's leak count recomputed under IDX.
-/
open Lean

def iSeeds : Array Name :=
  #[`VIRL2.HasType₂, `VIRL2.HasTypeA₂, `VIRL2.HasTypeL₂, `VIRC.inferA_sound, `VIRC.inferT_sound]
def iVirc : Array Name := #[`VIRC.Sim2, `VIRC.S2, `VIRC.NoOvf, `VIRC.Compose, `VIRC.NoOvfSrc]

def iUses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.ctors.foldl (init := v.type.getUsedConstants) fun acc k =>
      match env.find? k with
      | some ci => acc ++ ci.type.getUsedConstants
      | none => acc
  | some ci => ci.type.getUsedConstants
  | none => #[]

def iClosure (env : Environment) (cs : Array Name) : NameSet := Id.run do
  let mut dep : NameSet := iSeeds.foldl (init := {}) fun acc n => acc.insert n
  let mut changed := true
  while changed do
    changed := false
    for c in cs do
      if !dep.contains c && (iUses env c).any dep.contains then
        dep := dep.insert c
        changed := true
  return dep

#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut mism := 0
  for i in [0:names.size] do
    if env.getModuleIdx? names[i]! != some i then mism := mism + 1
  IO.println s!"IDXCHK moduleNames={names.size} moduleData={env.header.moduleData.size} position-vs-getModuleIdx mismatches={mism}"
  let sel := names.filter fun m => iVirc.contains m || (`S3).isPrefixOf m
  let mut pos := #[]
  for i in [0:names.size] do
    if iVirc.contains names[i]! || (`S3).isPrefixOf names[i]! then
      pos := pos ++ env.header.moduleData[i]!.constNames
  let mut idx := #[]
  for m in sel do
    match env.getModuleIdx? m with
    | some j => idx := idx ++ env.header.moduleData[j.toNat]!.constNames
    | none => throwError "no idx for {m}"
  -- bf-251 died here: VIRC.NoOvf and VIRC.NoOvfSrc are NOT in this environment (S3.Proved's closure reaches Sim2, S2 and Compose
  -- only), and this line threw on the first absent one. Absent modules are now named and skipped.
  let mut virc := #[]
  for m in iVirc do
    match env.getModuleIdx? m with
    | some j => virc := virc ++ env.header.moduleData[j.toNat]!.constNames
    | none => IO.println s!"IDXABSENT {m}"
  let dPos := iClosure env pos
  let dIdx := iClosure env idx
  let dVirc := iClosure env virc
  IO.println s!"IDXCOUNT modules={sel.size} pos-consts={pos.size} idx-consts={idx.size} virc-consts={virc.size} dep-pos={(pos.filter dPos.contains).size} dep-idx={(idx.filter dIdx.contains).size} dep-virc-only={(virc.filter dVirc.contains).size}"
  let mut thin := #[]
  for m in names do
    if (`Brownfield.S3T).isPrefixOf m then
      match env.getModuleIdx? m with
      | some j => thin := thin ++ env.header.moduleData[j.toNat]!.constNames
      | none => pure ()
  let mut leaks := 0
  for c in thin do
    leaks := leaks + ((iUses env c).filter dIdx.contains).size
  IO.println s!"IDXLEAK s3t-constants={thin.size} leaks-under-idx={leaks}"
