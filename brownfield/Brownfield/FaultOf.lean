/-
  row 1052 (PREDICTIONS-CJSON-DOMAIN): FROM A PROOF ABOUT `Triple` TO ONE ABOUT `TripleF`, by rewriting the proof term. TotalOf.lean's `totalise`, with the twins of TripleF.lean for those of TripleH.lean.
  A lemma "if the triple holds at the next block, it holds at this one" is made of rules that go one step forward. Read with the other twins the same proof says: if the run from the next block reaches a fault, so does the
  run from this one. `faultise c` adds `c.flt`, and the twins that it needs; the kernel checks each from nothing. It is refused for a proof that ends in a return, since a return is no fault and its rule has no twin,
  and for a proof that uses any other rule without one; `#faultise_rules` names them (READ-1055 F2).
  Nothing here is trusted. As in TotalOf.lean, a refused declaration is taken out of the environment again.
-/
import Brownfield.TotalOf
import Brownfield.TripleF

namespace Brownfield.FaultOf
open Lean Elab Command Brownfield.TotalOf

def target : Name := ``Brownfield.TF.TripleF

/-- The rules with a twin in TripleF.lean of the same type, `Triple` read as `TripleF`: the twin of `x` is called `xF`. -/
def rules (env : Environment) : NameMap Name := Id.run do
  let only : NameMap Name := ({} : NameMap Name).insert plain target
  let mut twins : Std.HashMap String Name := {}
  let some i := env.getModuleIdx? `Brownfield.TripleF | return only
  for t in env.header.moduleData[i.toNat]!.constNames do
    let .str (.str (.str .anonymous "Brownfield") "TF") s := t | continue
    if s.endsWith "F" && (env.find? t).any (· matches .thmInfo _) then twins := twins.insert (s.dropEnd 1).toString t
  let mut m := only
  for h : i in [0:env.header.moduleNames.size] do
    unless [`Brownfield, `VIRL2].contains env.header.moduleNames[i].getRoot do continue
    for c in env.header.moduleData[i]!.constNames do
      let .str _ s := c | continue
      let some t := twins[s]? | continue
      let (some (.thmInfo ci), some ti) := (env.find? c, env.find? t) | continue
      if TotalOf.subst only ci.type == ti.type then m := m.insert c t
  return m

partial def twin (rs : NameMap Name) (c : Name) : M Name := do
  if let some t := rs.find? c then return t
  unless ← speaks c do return c
  let t := c.str "flt"
  if let some ti := (← getEnv).find? t then
    if ti.isAxiom then throwError "faultise: {t} is an axiom"
    return t
  let ci ← getConstInfo c
  let some v := valueOf ci | throwError "faultise: {c} speaks of Triple and has no value to rewrite"
  let mut m : NameMap Name := {}
  for d in ci.type.getUsedConstants ++ v.getUsedConstants do
    let d' ← twin rs d
    if d' != d then m := m.insert d d'
  let type := TotalOf.subst m ci.type
  let value := TotalOf.subst m v
  let decl : Declaration := match ci with
    | .defnInfo i => .defnDecl { i with name := t, type, value, all := [t] }
    | _ => .thmDecl { name := t, levelParams := ci.levelParams, type, value }
  try withOptions (·.setBool `Elab.async false) (addDecl decl)
  catch e => throwError "faultise: the kernel refuses the twin of {c}: {e.toMessageData}"
  modify fun s => { s with made := s.made.push c }
  return t

/-- `faultise c d …` adds `c.flt`, `d.flt` and the twins that they need, each checked by the kernel. -/
elab "faultise " ids:ident+ : command => do
  let rs := rules (← getEnv)
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let env ← getEnv
    let (t, s) ← try liftCoreM <| (twin rs c).run {}
      catch e => setEnv env; throw e
    if t == c then throwError "faultise: {c} does not speak of Triple"
    logInfo m!"faultise: {t}, with {s.made.size} declarations rewritten: {s.made.toList}"

/-- The derived map, printed, and the rules of `totalise` that have no twin here. -/
elab "#faultise_rules" : command => do
  let env ← getEnv
  let rs := rules env
  let (tot, _) := ruleMap env
  logInfo m!"{rs.toList.length} constants have a twin of the same type: {rs.toList.map (·.1)}; rules of totalise without one: {(tot.toList.map (·.1)).filter (!rs.contains ·)}"

end Brownfield.FaultOf

#faultise_rules
