/-
  STATUS-vir row 591 (PREDICTIONS-STMT-RENAME): `#stmt_rename A B SRC DST`, the Expr-level form of row 536's TEXTUAL statement
  check (tools/check_mc_statements.py compared `#check` prints from a log after `Brownfield.MC.` → `Brownfield.`).
  - B's statement (a theorem's type, or a Prop-valued definition's value: `StmtId.stmtOf`) has every constant `SRC.x` replaced by
    `DST.x` (`Name.replacePrefix`). THE ALLOWANCE is that rename and nothing else, and it must fire (at least one constant).
  - The renamed statement must equal A's with no difference outside metadata (`StmtId.firstDiff`, which compares by `==`,
    alpha-equivalence): no unfolding, no `isDefEq`.
  - `norename` compares B's statement as it is: the control, which must FAIL wherever the rename fired.
  - A failure is a logged ERROR naming the first differing path; a pass is an info line with the count of constants renamed.
-/
import Brownfield.StmtId

namespace Brownfield.StmtRename
open Lean Meta Elab Command

/-- `e` with every constant `src.x` renamed to `dst.x`, and the distinct constants that were renamed. -/
def renameNs (src dst : Name) (e : Expr) : Expr × Array Name :=
  let under (n : Name) : Bool := src.isPrefixOf n && n != src
  let hit := e.getUsedConstants.filter under
  let e' := e.replace fun x =>
    match x with
    | .const n us => if under n then some (.const (n.replacePrefix src dst) us) else none
    | _ => none
  (e', hit)

/-- The check. Returns (passed, report). -/
def stmtRename (a b src dst : Name) (ren : Bool) : MetaM (Bool × String) := do
  let sa ← instantiateMVars (← Brownfield.StmtId.stmtOf a)
  let sb ← instantiateMVars (← Brownfield.StmtId.stmtOf b)
  let (sbR, hit) := renameNs src dst sb
  if ren && hit.isEmpty then
    return (false, s!"the rename {src} ↦ {dst} never fired")
  let sb' := if ren then sbR else sb
  let note := if ren then "renamed" else "named (norename: not renamed)"
  match Brownfield.StmtId.firstDiff sa sb' "stmt" with
  | none => return (true, s!"{hit.size} constant(s) {note}")
  | some p => return (false, p)

/-- `#stmt_rename A B SRC DST` checks B's statement against A's up to SRC.x ↦ DST.x; `… norename` without the rename. -/
elab "#stmt_rename " a:ident b:ident src:ident dst:ident nr:(&"norename")? : command => do
  let an ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let bn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (ok, msg) ← liftTermElabM <| stmtRename an bn src.getId dst.getId nr.isNone
  if ok then logInfo m!"STMT-RENAME {an} ≡ {bn} up to {src.getId} ↦ {dst.getId}: IDENTICAL ({msg})"
  else logError m!"STMT-RENAME {an} ≡ {bn} up to {src.getId} ↦ {dst.getId}: FAILS: {msg}"

end Brownfield.StmtRename
