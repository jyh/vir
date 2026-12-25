import VIRC.NoOvfSrc
/-!
STATUS-vir row 578, PREDICTIONS-S2B-THIN TH1: the typing-dependent declarations of the five ORIGINALS (compiler/VIRC/{Sim2, S2,
NoOvf, Compose, NoOvfSrc}), read from the ELABORATED constants: a second axis to tools/mk_s2b_thin.py's text closure.
- A theorem is dependent iff its TYPE uses a dependent constant (its original then has a statement the B chain cannot share).
- Any other constant is dependent iff its type or value uses one; an inductive iff its type or a constructor's type does.
- Seeds: the three judgements and the two soundness theorems the fat chain renames.
It prints `LEAN dep <name>` or `LEAN ind <name>` for EVERY constant the five modules declare (auxiliaries included), then a
count line. tools/thin_census_cmp.py joins these lines with the generator's 135 declarations.
-/
open Lean

def thinSeeds : Array Name :=
  #[`VIRL2.HasType₂, `VIRL2.HasTypeA₂, `VIRL2.HasTypeL₂, `VIRC.inferA_sound, `VIRC.inferT_sound]
def thinMods : Array Name := #[`VIRC.Sim2, `VIRC.S2, `VIRC.NoOvf, `VIRC.Compose, `VIRC.NoOvfSrc]

def thinUses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.ctors.foldl (init := v.type.getUsedConstants) fun acc k =>
      match env.find? k with
      | some ci => acc ++ ci.type.getUsedConstants
      | none => acc
  | some ci => ci.type.getUsedConstants
  | none => #[]

#eval show CoreM Unit from do
  let env ← getEnv
  let mut cs : Array Name := #[]
  for m in thinMods do
    match env.getModuleIdx? m with
    | some i => cs := cs ++ env.header.moduleData[i.toNat]!.constNames
    | none => throwError "module {m} is not imported"
  for s in thinSeeds do
    unless env.contains s do throwError "seed {s} is not a constant"
  let mut dep : NameSet := thinSeeds.foldl (init := {}) fun acc n => acc.insert n
  let mut changed := true
  while changed do
    changed := false
    for c in cs do
      if !dep.contains c && (thinUses env c).any dep.contains then
        dep := dep.insert c
        changed := true
  let mut nd := 0
  for c in cs do
    if dep.contains c then
      nd := nd + 1
      IO.println s!"LEAN dep {c}"
    else
      IO.println s!"LEAN ind {c}"
  IO.println s!"LEANCOUNT constants={cs.size} dependent={nd}"
