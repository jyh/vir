/-
  STATUS-vir row 991 (PREDICTIONS-TOTAL-OF): FROM A PARTIAL PROOF TO A TOTAL ONE, by rewriting the proof term.
  `Triple` (VIRL2/Logic.lean) says nothing about a run that never stops. `TripleH` (TripleH.lean, row 862) adds that the run
  REACHES a `ret`, and that file proves a total twin of each rule. A proof built from those rules alone is a total proof as
  soon as each rule is read as its twin. Row 862 did this for one program by rewriting the TEXT of four files and elaborating
  them again. `totalise c` does it for any theorem c by rewriting its proof TERM: every constant whose type or value speaks of
  `Triple` gets a twin `<name>.tot`, with `Triple` and the rules replaced, and the kernel checks each twin from nothing.
  Lean keeps a refused declaration AS AN AXIOM, so that later lines do not fail too; `totalise` puts the environment back
  first, and the control checks that nothing is left.
  Nothing here is trusted: the kernel checks each twin. The command fails when a proof takes `Triple` apart by itself, whatever it proves: a
  sound rule was refused for that alone until it got a twin by hand (TripleHMore.lean). TotalOfControl.lean has a program that loops for
  ever: its partial triple is proved, by taking `Triple` apart, as any such proof must; `totalise` is refused, and no total triple holds of it.
  The map from rules to twins is DERIVED: a theorem `xH` of TripleH.lean or TripleHMore.lean is the twin of every theorem `x` of the
  repository whose type, with `Triple` replaced, is its type. One rule has a twin with one premise more (`step_back`), so it is
  not in the map, and a proof that uses it outside `jump_congr` is refused.
-/
import Brownfield.TripleH
import Brownfield.TripleHMore
import Lean.Elab.Command

namespace Brownfield.TotalOf
open Lean Elab Command

def plain : Name := ``VIRL2.Triple
def total : Name := ``Brownfield.TH.TripleH

/-- The value of a theorem or of a definition. -/
def valueOf : ConstantInfo → Option Expr
  | .thmInfo i => some i.value
  | .defnInfo i => some i.value
  | _ => none

def subst (m : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (m.find? n).map fun n' => .const n' us
    | _ => none

/-- The rules with a hand-proved twin of the same type, and the names `…H` that are no such twin. The twins are the theorems of
    TripleH.lean and TripleHMore.lean; a rule is any theorem of the repository with the same last name, less the `H`. -/
def ruleMap (env : Environment) : NameMap Name × Array Name := Id.run do
  let only : NameMap Name := ({} : NameMap Name).insert plain total
  let mut twins : Std.HashMap String Name := {}
  for mod in [`Brownfield.TripleH, `Brownfield.TripleHMore] do
    let some i := env.getModuleIdx? mod | continue
    for t in env.header.moduleData[i.toNat]!.constNames do
      let .str (.str (.str .anonymous "Brownfield") "TH") s := t | continue
      if s.endsWith "H" && (env.find? t).any (· matches .thmInfo _) then twins := twins.insert (s.dropEnd 1).toString t
  let mut m := only
  let mut used : NameSet := {}
  for h : i in [0:env.header.moduleNames.size] do
    unless [`Brownfield, `VIRL2].contains env.header.moduleNames[i].getRoot do continue
    for c in env.header.moduleData[i]!.constNames do
      let .str _ s := c | continue
      let some t := twins[s]? | continue
      let (some (.thmInfo ci), some ti) := (env.find? c, env.find? t) | continue
      if subst only ci.type == ti.type then
        m := m.insert c t
        used := used.insert t
  return (m, (twins.toArray.map (·.2)).filter (!used.contains ·))

structure St where
  speaks : NameMap Bool := {}
  made : Array Name := #[]

abbrev M := StateRefT St CoreM

/-- Does c's type or value speak of `Triple`, at any depth? Only this repository's modules can. -/
partial def speaks (c : Name) : M Bool := do
  if c == plain then return true
  if let some b := (← get).speaks.find? c then return b
  let env ← getEnv
  if let some i := env.getModuleIdxFor? c then
    unless [`Brownfield, `VIRL2, `VIRC, `S3].contains env.header.moduleNames[i.toNat]!.getRoot do return false
  modify fun s => { s with speaks := s.speaks.insert c false }
  let some ci := env.find? c | return false
  for d in ci.type.getUsedConstants ++ ((valueOf ci).map (·.getUsedConstants)).getD #[] do
    if ← speaks d then
      modify fun s => { s with speaks := s.speaks.insert c true }
      return true
  return false

partial def twin (rules : NameMap Name) (c : Name) : M Name := do
  if let some t := rules.find? c then return t
  unless ← speaks c do return c
  let t := c.str "tot"
  if let some ti := (← getEnv).find? t then
    if ti.isAxiom then throwError "totalise: {t} is an axiom"
    return t
  let ci ← getConstInfo c
  let some v := valueOf ci | throwError "totalise: {c} speaks of Triple and has no value to rewrite"
  let mut m : NameMap Name := {}
  for d in ci.type.getUsedConstants ++ v.getUsedConstants do
    let d' ← twin rules d
    if d' != d then m := m.insert d d'
  let type := subst m ci.type
  let value := subst m v
  let decl : Declaration := match ci with
    | .defnInfo i => .defnDecl { i with name := t, type, value, all := [t] }
    | _ => .thmDecl { name := t, levelParams := ci.levelParams, type, value }
  try withOptions (·.setBool `Elab.async false) (addDecl decl)
  catch e => throwError "totalise: the kernel refuses the total twin of {c}: {e.toMessageData}"
  modify fun s => { s with made := s.made.push c }
  return t

/-- `totalise c` adds `c.tot` and the twins that it needs, each checked by the kernel. -/
elab "totalise " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (rules, _) := ruleMap (← getEnv)
  let env ← getEnv
  let (t, s) ← try liftCoreM <| (twin rules c).run {}
    catch e => setEnv env; throw e
  if t == c then throwError "totalise: {c} does not speak of Triple"
  logInfo m!"totalise: {t}, with {s.made.size} declarations rewritten: {s.made.toList}"

/-- The derived map, printed. -/
elab "#totalise_rules" : command => do
  let (rules, odd) := ruleMap (← getEnv)
  logInfo m!"{rules.toList.length} constants have a twin of the same type: {rules.toList.map (·.1)}; not so: {odd.toList}"

end Brownfield.TotalOf

#totalise_rules
