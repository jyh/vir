import Brownfield.S2B.NoOvfSrcT
import S3.Proved
/-!
STATUS-vir row 578, PREDICTIONS-S2B-THIN TH2–TH5: the THIN B chain and S3's whole edge closure (S3.Proved) in ONE file.
The import header IS the clash test (TH2): it elaborates only if no constant is declared twice.
The #eval derives everything it checks (no typed list):
- ORIG = the dependent constants of the five ORIGINAL modules, by the same closure as attempts/ThinCensus.lean.
- For EVERY constant the five thin modules declare, one line `THIN <name> twin=<dep|ind|none> B=<0|1> leak=<n>`:
  twin = the status of VIRC.<s> for VIRC.B.<s> (none: no original twin); B = its type/value uses a B constant (a VIRC.B.*
  name or a TypingB/InferB name); leak = how many ORIG constants it uses (TH3 predicts 0 for every line).
- PLANT: a definition in THIS file that uses VIRC.SRel, checked the same way (the leak count must be ≥ 1: the check can fire).
- S2INIT: which relation and judgement VIRC.B.s2_init's statement uses (TH4).
-/
open Lean

def probeSeeds : Array Name :=
  #[`VIRL2.HasType₂, `VIRL2.HasTypeA₂, `VIRL2.HasTypeL₂, `VIRC.inferA_sound, `VIRC.inferT_sound]
def probeOrig : Array Name := #[`VIRC.Sim2, `VIRC.S2, `VIRC.NoOvf, `VIRC.Compose, `VIRC.NoOvfSrc]
def probeThin : Array Name :=
  #[`Brownfield.S2B.Sim2T, `Brownfield.S2B.S2T, `Brownfield.S2B.NoOvfT, `Brownfield.S2B.ComposeT, `Brownfield.S2B.NoOvfSrcT]

def probeUses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.ctors.foldl (init := v.type.getUsedConstants) fun acc k =>
      match env.find? k with
      | some ci => acc ++ ci.type.getUsedConstants
      | none => acc
  | some ci => ci.type.getUsedConstants
  | none => #[]

def probeModConsts (env : Environment) (ms : Array Name) : CoreM (Array Name) := do
  let mut cs := #[]
  for m in ms do
    match env.getModuleIdx? m with
    | some i => cs := cs ++ env.header.moduleData[i.toNat]!.constNames
    | none => throwError "module {m} is not imported"
  return cs

/-- A B constant: declared in VIRC.B, or one of TypingB's / InferB's names. -/
def probeIsB (n : Name) : Bool :=
  (`VIRC.B).isPrefixOf n ||
  [`VIRL2.HasTypeB, `VIRL2.HasTypeAB, `VIRL2.HasTypeLB, `VIRL2.hasCapB, `VIRL2.MaskB, `VIRL2.SplitB,
   `VIRC.inferA_soundB, `VIRC.inferT_soundB].any (·.isPrefixOf n)

def probePlant : Prop := ∀ T lay τ a b, VIRC.SRel T lay τ a b → True

#eval show CoreM Unit from do
  let env ← getEnv
  let orig ← probeModConsts env probeOrig
  let mut dep : NameSet := probeSeeds.foldl (init := {}) fun acc n => acc.insert n
  let mut changed := true
  while changed do
    changed := false
    for c in orig do
      if !dep.contains c && (probeUses env c).any dep.contains then
        dep := dep.insert c
        changed := true
  let thin ← probeModConsts env probeThin
  let mut leaks := 0
  let mut nB := 0
  let mut twinDep := 0
  let mut twinDepNoB := 0
  for c in thin do
    let us := probeUses env c
    let l := (us.filter dep.contains).size
    let b := us.any probeIsB
    let twin := c.replacePrefix `VIRC.B `VIRC
    let ts := if !(`VIRC.B).isPrefixOf c || !env.contains twin then "none" else if dep.contains twin then "dep" else "ind"
    leaks := leaks + l
    if b then nB := nB + 1
    if ts == "dep" then
      twinDep := twinDep + 1
      if !b then twinDepNoB := twinDepNoB + 1
    IO.println s!"THIN {c} twin={ts} B={if b then 1 else 0} leak={l}"
  IO.println s!"THINCOUNT constants={thin.size} leaks={leaks} B-using={nB} twin-dep={twinDep} twin-dep-without-B={twinDepNoB} orig-dependent={(orig.filter dep.contains).size}"
  let pl := ((probeUses env `probePlant).filter dep.contains).size
  IO.println s!"PLANT probePlant leak={pl}"
  match env.find? `VIRC.B.s2_init with
  | some ci =>
    let us := ci.type.getUsedConstants
    IO.println s!"S2INIT B.SRel={us.contains `VIRC.B.SRel} SRel={us.contains `VIRC.SRel} HasTypeB={us.contains `VIRL2.HasTypeB} HasType₂={us.contains `VIRL2.HasType₂}"
  | none => IO.println "S2INIT absent"

#check @VIRC.B.s2_init
#print axioms VIRC.B.s2_init
#print axioms VIRC.B.compile_refines_noovf
#check @S3.compile_x86_proved
