/-
  STATUS-vir row 993 (PREDICTIONS-CLOSED-CALLS): A CLOSED CALL OF ONE THEOREM FROM A CLOSED CALL OF ANOTHER, by the names of the premises. GENERIC.
  `closed_call new as name from term`: term applies an old x86 theorem to closed arguments. The new theorem is applied to
  - the old call's argument of the same name, where there is one;
  - for the context and the program: what the new theorem's own equations `hCdef` and `hp` say, so that both hold by `rfl`;
  - for the facts about the program's code: proofs for THAT program, its size, needs and stub by the kernel's evaluation, its addresses from its size
    (`canon_of_bytes`). If the old call is about the same program, its facts are taken over;
  - for the two premises on the room, whose numbers are the new theorem's: their decision;
  - for a premise that the old call does not have: the term that `with` gives for it, or its decision. The command names the ones that it decides.
  The result is the theorem `name`, with no premise. The kernel checks it whole; nothing here is trusted.
-/
import Brownfield.X86Concrete
import Lean.Elab.Command

namespace Brownfield.CC
open Lean Elab Command Term Meta

theorem canon_of_bytes {T : VIRC.Table} {M : VIRC.WCode}
    (h : S3.bytes (S3.ctxOfU ilen15 T M base0) (S3.allCode (S3.ctxOfU ilen15 T M base0) T M) < 2 ^ 40) :
    ∀ a i, (S3.lower3u ilen15 T M base0).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (S3.ctxOfU ilen15 T M base0) base0 (S3.allCode (S3.ctxOfU ilen15 T M base0) T M) := X86.at?_mem_at hi
  have hb : base0.toNat = 0x400000 := by decide
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem lt64 {n : Nat} (h : n < 2 ^ 40) : n < 2 ^ 64 := Nat.lt_trans h (by decide)

/-- `addDecl`, waiting for the kernel: checked later, a refused declaration would stop nothing here, and `closed_call` would report it as made. The kernel's
    work is not charged to the elaborator's heartbeats, as it is not when the check is later. -/
def checked (d : Declaration) : CoreM Unit := do
  let h ← IO.getNumHeartbeats
  withOptions (·.setBool `Elab.async false) (addDecl d)
  IO.setNumHeartbeats h

/-- d, by the kernel's evaluation of its decision: a theorem of its own, so that it is evaluated once. -/
def decided (d : Expr) : TermElabM Expr := do
  let d ← instantiateMVars d
  if d.hasMVar || d.hasFVar then throwError "closed_call: not a closed statement{indentExpr d}"
  let inst ← synthInstance (mkApp (Lean.mkConst ``Decidable) d)
  let value := mkApp3 (Lean.mkConst ``of_decide_eq_true) d inst (mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  let n ← mkFreshUserName `closed_fact
  try checked (.thmDecl { name := n, levelParams := [], type := d, value })
  catch _ => throwError "closed_call: the kernel does not find this true{indentExpr d}"
  return Lean.mkConst n

/-- The premises of a theorem that the arguments of a closed call meet, by name, and the right side of its equation `hCdef`. -/
def argsOf (e : Expr) : MetaM (NameMap Expr × Expr) := do
  let .const src _ := e.getAppFn | throwError "closed_call: not an application of a theorem{indentExpr e}"
  let mut ty := (← getConstInfo src).type
  let mut m : NameMap Expr := {}
  let mut code := Lean.mkConst ``Unit
  for a in e.getAppArgs do
    let .forallE n d b _ := ty | throwError "closed_call: too many arguments"
    if n == `hCdef then code := d.appArg!
    unless m.contains n do m := m.insert n a
    ty := b.instantiate1 a
  return (m, code)

syntax "closed_call " ident " as " ident " from " term (" with " ident " := " term)? : command

elab_rules : command
| `(closed_call $new as $name from $t $[with $xs := $xv]?) => liftTermElabM do
  let old ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let (m₀, code) ← argsOf (← instantiateMVars old)
  let m : NameMap Expr ← match xs, xv with
    | some x, some v => pure (m₀.insert x.getId (← elabTermAndSynthesize v none))
    | _, _ => pure m₀
  let get (n : Name) : TermElabM Expr := match m.find? n with
    | some v => pure v
    | none => throwError "closed_call: the old call has no {n}"
  let c ← realizeGlobalConstNoOverloadWithInfo new
  let mut ty := (← getConstInfo c).type
  let mut e := Lean.mkConst c
  let mut same := false
  let mut h40 := Lean.mkConst ``Unit
  let mut asked : Array Name := #[]
  let mut done := false
  while !done do
    let .forallE n d b _ := ty | break
    let d ← instantiateMVars d
    let v ← if d.isConstOf ``S3.Ctx3 || d.isConstOf ``X86.Program then mkFreshExprMVar d else match n with
      | `hCdef | `hp =>
        let rhs := d.appArg!
        unless ← isDefEq d.appFn!.appArg! rhs do throwError "closed_call: {n}"
        if n == `hCdef then same := rhs == code
        mkEqRefl rhs
      | `hbytes =>
        if same then get n else
          h40 ← decided (← mkAppM ``LT.lt #[d.appFn!.appArg!, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 40]])
          mkAppM ``lt64 #[h40]
      | `hcanon => if same then get n else mkAppM ``canon_of_bytes #[h40]
      | `hNm | `hNt | `hstub => if same then get n else decided d
      | `hEnv | `hStk => asked := asked.push n; decided d
      | _ => match m.find? n with
        | some v => pure v
        | none => asked := asked.push n; decided d
    e := mkApp e v
    ty := b.instantiate1 v
    done := !ty.isForall
  let r := (← getCurrNamespace) ++ name.getId
  checked (.thmDecl { name := r, levelParams := [], type := ← instantiateMVars ty, value := ← instantiateMVars e })
  logInfo m!"CLOSED {r}: {if same then "the old program's facts" else "the program's facts evaluated"}; decided: {asked}"

end Brownfield.CC

#print axioms Brownfield.CC.canon_of_bytes
