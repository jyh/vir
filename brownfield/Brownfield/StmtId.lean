/-
  STATUS-vir row 583 step 2 (PREDICTIONS-STMT-ID; design SURVEY-STMT-ID and its Addendum 1): `#stmt_id G B`, a machine check that
  theorem B's statement IS generic theorem G's statement at B's arguments, up to ONE named change, the value.
  - Both statements end in the same five binders, `∀ a σ' w, Steps₂ … → Atom.eval a = some w → BODY`. G's binders are opened as
    metavariables and B's as free variables, so G's 40 outer binders are instantiated at whatever B's statement says.
  - THE ALLOWANCE (the only one): in B's BODY, `VIRC.valOf X` with X not the bound `w` is rewritten to `VIRC.valOf w`. That is
    change (c), the program's value for the run's. It must fire EXACTLY ONCE. `noallow` turns it off (the control).
  - The five binder types and the BODY are unified (`isDefEq`). Then, after `instantiateMVars`, each must be SYNTACTICALLY equal
    (`==`) to B's, so no definitional unfolding is ever taken for identity.
  - A failure is a logged ERROR naming the first differing path. A pass is an info line with the allowance's count.
  For a `def … : Prop`, B's statement is its value, so a planted variant can be checked without a `sorry`.
-/
import Lean

namespace Brownfield.StmtId
open Lean Meta Elab Command

/-- The statement of a constant: a theorem's type, or a `Prop`-valued definition's value. -/
def stmtOf (n : Name) : MetaM Expr := do
  match ← getConstInfo n with
  | .thmInfo t => return t.type
  | .defnInfo d => return if d.type.isProp then d.value else d.type
  | ci => return ci.type

/-- The allowance: every `VIRC.valOf X` with X ≠ w becomes `VIRC.valOf w`; the state counts the rewrites. -/
partial def allowVal (w : Expr) : Expr → StateM Nat Expr
  | e@(.app f x) => do
    if e.isAppOfArity `VIRC.valOf 1 && x != w then
      modify (· + 1)
      return .app f w
    return .app (← allowVal w f) (← allowVal w x)
  | .lam n t b bi => return .lam n (← allowVal w t) (← allowVal w b) bi
  | .forallE n t b bi => return .forallE n (← allowVal w t) (← allowVal w b) bi
  | .letE n t v b nd => return .letE n (← allowVal w t) (← allowVal w v) (← allowVal w b) nd
  | .mdata m x => return .mdata m (← allowVal w x)
  | .proj s i x => return .proj s i (← allowVal w x)
  | e => return e

/-- The first path where two expressions differ (mdata is looked through), or none. With `wild`, a metavariable on the LEFT (G's
  side) matches anything: a FAILED `isDefEq` rolls back its partial assignments, so G's body still holds metavariables where B
  has terms, and a strict diff stops at the first of them (bf-301's R1 stopped at R3's `C`, not at the planted σ). `wild` is for
  the failure message ONLY; the syntactic re-check after a successful unification stays strict. -/
partial def firstDiff (a b : Expr) (path : String) (wild : Bool := false) : Option String :=
  if a == b then none else
  match a, b with
  | .mvar _, _ => if wild then none else some s!"{path}: {(toString a).take 160} ≠ {(toString b).take 160}"
  | .mdata _ x, y => firstDiff x y path wild
  | x, .mdata _ y => firstDiff x y path wild
  | .app f₁ x₁, .app f₂ x₂ =>
    match firstDiff f₁ f₂ (path ++ ".fn") wild with
    | some p => some p
    | none => firstDiff x₁ x₂ (path ++ ".arg") wild
  | .lam _ t₁ b₁ _, .lam _ t₂ b₂ _ =>
    match firstDiff t₁ t₂ (path ++ ".lamTy") wild with
    | some p => some p
    | none => firstDiff b₁ b₂ (path ++ ".lamBody") wild
  | .forallE _ t₁ b₁ _, .forallE _ t₂ b₂ _ =>
    match firstDiff t₁ t₂ (path ++ ".piTy") wild with
    | some p => some p
    | none => firstDiff b₁ b₂ (path ++ ".piBody") wild
  | _, _ => some s!"{path}: {(toString a).take 160} ≠ {(toString b).take 160}"

/-- The check. Returns (passed, report). -/
def stmtId (g b : Name) (allow : Bool) : MetaM (Bool × String) := do
  let tG ← stmtOf g
  let tB ← stmtOf b
  forallTelescope tB fun xs bodyB => do
    let (ms, _, bodyG) ← forallMetaTelescope tG
    if xs.size < 5 || ms.size < 5 then
      return (false, s!"fewer than five binders ({xs.size}, {ms.size})")
    let xT := xs.extract (xs.size - 5) xs.size
    let mT := ms.extract (ms.size - 5) ms.size
    let w := xT[2]!
    let (bodyB', n) := Id.run ((allowVal w bodyB).run 0)
    if allow && n != 1 then
      return (false, s!"the allowance fired {n} times, not once")
    if !allow && n != 0 then
      return (false, s!"noallow, but {n} value(s) differ from w")
    let bodyB'' := if allow then bodyB' else bodyB
    for i in [0:5] do
      let tGi ← inferType mT[i]!
      let tBi ← inferType xT[i]!
      unless ← isDefEq tGi tBi do
        let tGi ← instantiateMVars tGi
        return (false, s!"tail binder {i}'s type: {(firstDiff tGi tBi "type" (wild := true)).getD "?"}")
      unless ← isDefEq mT[i]! xT[i]! do
        return (false, s!"tail binder {i} could not be identified")
    let ok ← isDefEq bodyG bodyB''
    let bodyG ← instantiateMVars bodyG
    unless ok do
      return (false, s!"body: {(firstDiff bodyG bodyB'' "body" (wild := true)).getD "(isDefEq failed; no difference outside G's metavariables)"}")
    for i in [0:5] do
      let tGi ← instantiateMVars (← inferType mT[i]!)
      let tBi ← inferType xT[i]!
      if let some p := firstDiff tGi tBi s!"binder{i}" then
        return (false, s!"defeq but NOT syntactic at {p}")
    if let some p := firstDiff bodyG bodyB'' "body" then
      return (false, s!"defeq but NOT syntactic at {p}")
    return (true, s!"the allowance fired {n} time(s)")

/-- `#stmt_id G B` checks B's statement against G's with the value allowance; `#stmt_id G B noallow` without it. -/
elab "#stmt_id " g:ident b:ident na:(&"noallow")? : command => do
  let gn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo g
  let bn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (ok, msg) ← liftTermElabM <| stmtId gn bn na.isNone
  if ok then logInfo m!"STMT-ID {gn} ⊒ {bn}: IDENTICAL ({msg})"
  else logError m!"STMT-ID {gn} ⊒ {bn}: FAILS: {msg}"

end Brownfield.StmtId
