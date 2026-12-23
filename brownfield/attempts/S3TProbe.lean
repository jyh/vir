import Brownfield.S3T.Proved
/-!
STATUS-vir row 579, PREDICTIONS-S2B-X86 X2–X5: S3's B variants (Brownfield.S3T.*) over the thin chain, beside S3 itself.
The import header elaborates only if nothing is declared twice (S3T.Proved imports S3.Proved and the thin chain).
The #eval derives everything it checks (no typed list):
- ORIG = the dependent constants of the five ORIGINAL VIRC modules and of EVERY `S3.*` module in this environment, by
  attempts/ThinCensus.lean's closure (same seeds).
- For EVERY constant the `Brownfield.S3T.*` modules declare: `S3T <name> twin=<dep|ind|none> B=<0|1> leak=<n>`, where the twin of
  S3.B.<s> is S3.<s>; X3 predicts leak=0 on every line.
- PLANT: a definition in THIS file whose value is an original dependent S3 theorem (the leak count must be ≥ 1).
- X86: which relation and judgement S3.B.compile_x86_proved's statement uses (X4).
-/
open Lean

def xSeeds : Array Name :=
  #[`VIRL2.HasType₂, `VIRL2.HasTypeA₂, `VIRL2.HasTypeL₂, `VIRC.inferA_sound, `VIRC.inferT_sound]
def xVirc : Array Name := #[`VIRC.Sim2, `VIRC.S2, `VIRC.NoOvf, `VIRC.Compose, `VIRC.NoOvfSrc]

def xUses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.ctors.foldl (init := v.type.getUsedConstants) fun acc k =>
      match env.find? k with
      | some ci => acc ++ ci.type.getUsedConstants
      | none => acc
  | some ci => ci.type.getUsedConstants
  | none => #[]

def xConsts (env : Environment) (keep : Name → Bool) : Array Name := Id.run do
  let mut cs := #[]
  for i in [0:env.header.moduleNames.size] do
    if keep env.header.moduleNames[i]! then
      cs := cs ++ env.header.moduleData[i]!.constNames
  return cs

def xIsB (n : Name) : Bool :=
  (`VIRC.B).isPrefixOf n || (`S3.B).isPrefixOf n ||
  [`VIRL2.HasTypeB, `VIRL2.HasTypeAB, `VIRL2.HasTypeLB, `VIRL2.hasCapB, `VIRL2.MaskB, `VIRL2.SplitB,
   `VIRC.inferA_soundB, `VIRC.inferT_soundB].any (·.isPrefixOf n)

noncomputable def xPlant := @S3.srel_reach

#eval show CoreM Unit from do
  let env ← getEnv
  let orig := xConsts env fun m => xVirc.contains m || (`S3).isPrefixOf m
  let nS3 := (env.header.moduleNames.filter fun m => (`S3).isPrefixOf m).size
  let mut dep : NameSet := xSeeds.foldl (init := {}) fun acc n => acc.insert n
  let mut changed := true
  while changed do
    changed := false
    for c in orig do
      if !dep.contains c && (xUses env c).any dep.contains then
        dep := dep.insert c
        changed := true
  let thin := xConsts env fun m => (`Brownfield.S3T).isPrefixOf m
  let mut leaks := 0
  let mut nB := 0
  let mut twinDep := 0
  let mut twinDepNoB := 0
  for c in thin do
    let us := xUses env c
    let l := (us.filter dep.contains).size
    let b := us.any xIsB
    let twin := c.replacePrefix `S3.B `S3
    let ts := if !(`S3.B).isPrefixOf c || !env.contains twin then "none" else if dep.contains twin then "dep" else "ind"
    leaks := leaks + l
    if b then nB := nB + 1
    if ts == "dep" then
      twinDep := twinDep + 1
      if !b then twinDepNoB := twinDepNoB + 1
    IO.println s!"S3T {c} twin={ts} B={if b then 1 else 0} leak={l}"
  IO.println s!"S3TCOUNT s3-modules={nS3} constants={thin.size} leaks={leaks} B-using={nB} twin-dep={twinDep} twin-dep-without-B={twinDepNoB} orig-dependent={(orig.filter dep.contains).size}"
  IO.println s!"PLANT xPlant leak={((xUses env `xPlant).filter dep.contains).size}"
  match env.find? `S3.B.compile_x86_proved with
  | some ci =>
    let us := ci.type.getUsedConstants
    IO.println s!"X86 B.EnvRel={us.contains `VIRC.B.EnvRel} EnvRel={us.contains `VIRC.EnvRel} B.VRel={us.contains `VIRC.B.VRel} VRel={us.contains `VIRC.VRel} HasTypeB={us.contains `VIRL2.HasTypeB} HasType₂={us.contains `VIRL2.HasType₂}"
  | none => IO.println "X86 absent"

#check @S3.B.compile_x86_proved
#print axioms S3.B.compile_x86_proved
#print axioms S3.B.word_no_fault
