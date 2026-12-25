/-
  STATUS-vir row 998 (PREDICTIONS-FN-CLOSED): `closed_call` (ClosedCall.lean) for a theorem whose start state has words behind the first environment. GENERIC.
  `closed_call_behind new as name from term behind x y …`: term applies an old x86 theorem to closed arguments, x, y, … are scalar arguments of it, by name. The old call's layout,
  start state and the two facts about them are replaced by Behind.lean's, with the words `BitVec.ofInt 64 x`, … behind; then as `closed_call`: an argument of the same name is taken
  over, the program is read from the new theorem's own equations, its facts are evaluated by the kernel, the room is decided. The kernel checks the result whole.
-/
import Brownfield.ClosedCall
import Brownfield.Behind

namespace Brownfield.CC
open Lean Elab Command Term Meta

/-- The old call's arguments with the start state changed. -/
def moved (e : Expr) (xs : Array Name) : TermElabM (NameMap Expr) := do
  let (m, _) ← argsOf e
  let .const src _ := e.getAppFn | throwError "closed_call_behind: not an application of a theorem"
  let mut ty := (← getConstInfo src).type
  let mut lay : Option (Name × Expr) := none
  let mut cpu : Option (Name × Expr) := none
  let mut ok : Option (Name × Expr) := none
  let mut dr : Option (Name × Expr × Expr) := none
  for a in e.getAppArgs do
    let .forallE n d b _ := ty | throwError "closed_call_behind: too many arguments"
    if d.isConstOf ``S3.Lay3 then lay := some (n, a)
    if d.isConstOf ``X86.Cpu then cpu := some (n, a)
    if d.isAppOf ``S3.Lay3.Ok then ok := some (n, a)
    if d.isAppOf ``S3.DriverCall then dr := some (n, a, d.getAppArgs[1]!)
    ty := b.instantiate1 a
  let (some (nL, L), some (nS, s), some (nO, hL), some (nD, hD, ρ₀)) := (lay, cpu, ok, dr)
    | throwError "closed_call_behind: the old call has no layout, state or start"
  let ws ← xs.mapM fun x => match m.find? x with
    | some v => do
      let v ← if (← inferType v).isConstOf ``Nat then mkAppM ``Int.ofNat #[v] else pure v   -- adler32_z's length is a natural number in its theorem
      mkAppM ``BitVec.ofInt #[mkNatLit 64, v]
    | none => throwError "closed_call_behind: the old call has no argument {x}"
  let xsE ← mkListLit (← mkAppM ``BitVec #[mkNatLit 64]) ws.toList
  let len := mkNatLit xs.size
  let room ← decided (← mkAppM ``LE.le #[← mkAppM ``HMul.hMul #[mkNatLit 8, ← mkAppM ``List.length #[xsE]],
    ← mkAppM ``HSub.hSub #[← mkAppM ``BitVec.toNat #[← mkAppM ``S3.Lay3.env0 #[L]], ← mkAppM ``BitVec.toNat #[← mkAppM ``S3.Lay3.envLo #[L]]]])
  let all ← mkAppM ``HAppend.hAppend #[ρ₀, xsE]
  return (((m.insert nL (← mkAppM ``BH.lower #[L, len])).insert nS (← mkAppM ``BH.behind #[L, all, len, s])).insert
    nO (← mkAppM ``BH.lower_ok #[hL, room])).insert nD (← mkAppM ``BH.driver_behind #[hD, hL, xsE, room])

syntax "closed_call_behind " ident " as " ident " from " term (" with " ident " := " term)? " behind " ident+ : command

elab_rules : command
| `(closed_call_behind $new as $name from $t $[with $wx := $wv]? behind $xs*) => liftTermElabM do
  let old ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let m₀ ← moved (← instantiateMVars old) (xs.map (·.getId))
  let m : NameMap Expr ← match wx, wv with
    | some x, some v => pure (m₀.insert x.getId (← elabTermAndSynthesize v none))
    | _, _ => pure m₀
  let c ← realizeGlobalConstNoOverloadWithInfo new
  let mut ty := (← getConstInfo c).type
  let mut e := Lean.mkConst c
  let mut h40 := Lean.mkConst ``Unit
  let mut asked : Array Name := #[]
  let mut done := false
  while !done do
    let .forallE n d b _ := ty | break
    let d ← instantiateMVars d
    let v ← if d.isConstOf ``S3.Ctx3 || d.isConstOf ``X86.Program then mkFreshExprMVar d else match n with
      | `hCdef | `hp =>
        let rhs := d.appArg!
        unless ← isDefEq d.appFn!.appArg! rhs do throwError "closed_call_behind: {n}"
        mkEqRefl rhs
      | `hbytes =>
        h40 ← decided (← mkAppM ``LT.lt #[d.appFn!.appArg!, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 40]])
        mkAppM ``lt64 #[h40]
      | `hcanon => mkAppM ``canon_of_bytes #[h40]
      | `hNm | `hNt | `hstub => decided d
      | `hEnv | `hStk => asked := asked.push n; decided d
      | _ => match m.find? n with
        | some v => pure v
        | none => asked := asked.push n; decided d
    e := mkApp e v
    ty := b.instantiate1 v
    done := !ty.isForall
  let r := (← getCurrNamespace) ++ name.getId
  checked (.thmDecl { name := r, levelParams := [], type := ← instantiateMVars ty, value := ← instantiateMVars e })
  logInfo m!"CLOSED {r}: behind {xs.map (·.getId)}; decided: {asked}"

end Brownfield.CC
