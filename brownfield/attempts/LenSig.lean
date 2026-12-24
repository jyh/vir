/-
  row 1111 (PREDICTIONS-OVERFLOW, OV4): the signatures of the two programs' labels, as part 0's joining finds them (attempts/LenOk.lean's text up to its last part), printed as terms for Brownfield/LenBlind.lean's `Sig`. A print and no theorem.
-/
import Brownfield.S2B.RanBehind
import Brownfield.S2B.RanUcFull

namespace Brownfield.LenSig
open VIRC VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB

inductive Sh where
  | len
  | con (n : Nat)
  | any
  deriving DecidableEq

def Sh.str : Sh → String
  | .len => "L"
  | .con n => toString n
  | .any => "_"

def strs (s : List Sh) : String := "[" ++ String.intercalate " " (s.map Sh.str) ++ "]"

def Sh.join : Sh → Sh → Sh
  | .len, _ => .len
  | _, .len => .len
  | .con a, .con b => if a = b then .con a else .any
  | _, _ => .any

def isVal : Sh → Bool
  | .len => false
  | _ => true

/-- One word that is no length. -/
def one (what : String) : List Sh → Except String Unit
  | [x] => if isVal x then .ok () else .error (what ++ " is a length")
  | s => .error (what ++ " has " ++ toString s.length ++ " words")

def shO (τ : List Sh) : WOpd → Except String (List Sh)
  | .slice off n => if off + n ≤ τ.length then .ok ((τ.drop off).take n) else .error "a slice outside of the environment"
  | .imm ws => .ok (ws.map fun w => .con w.toNat)
  | .arith _ a b => do
    one "an operand of arithmetic" (← shO τ a)
    one "an operand of arithmetic" (← shO τ b)
    return [.any]
  | .bnot a => do
    one "an operand of bnot" (← shO τ a)
    return [.any]
  | .cat a b => return (← shO τ a) ++ (← shO τ b)
  | .take n a => return (← shO τ a).take n
  | .drop n a => return (← shO τ a).drop n
  | .tag t pad a => return .con t.toNat :: (← shO τ a) ++ List.replicate pad (.con 0)

def joinO : Option (List Sh) → Option (List Sh) → Except String (Option (List Sh))
  | none, b => .ok b
  | a, none => .ok a
  | some a, some b => if a.length = b.length then .ok (some (List.zipWith Sh.join a b)) else .error s!"two results of {a.length} and {b.length} words"

/-- What is known of each label: what it is called with, what it gives; and how many loads, stores and operators were read. -/
structure St where
  args : List (Option (List Sh))
  res : List (Option (List Sh))
  acc : Nat := 0

abbrev M := StateT St (Except String)

def lift (x : Except String α) : M α := fun s => x.map (·, s)
def tick : M Unit := modify fun s => { s with acc := s.acc + 1 }

/-- The shapes of a code's result; `none` as long as no way to its end is known. -/
def shC (τ : List Sh) : WCode → M (Option (List Sh))
  | .ret o => return some (← lift (shO τ o))
  | .letE c₁ c₂ => do
    match ← shC τ c₁ with
    | none => return none
    | some r => shC (r ++ τ) c₂
  | .load off idx c => do
    tick
    lift (one "a load's index" (← lift (shO τ idx)))
    lift (one "a load's address" ((τ.drop off).take 1))
    shC (.any :: τ) c
  | .store off idx v c => do
    tick
    lift (one "a store's index" (← lift (shO τ idx)))
    lift (one "a value that is stored" (← lift (shO τ v)))
    lift (one "a store's address" ((τ.drop off).take 1))
    shC ((τ.drop off).take 2 ++ τ) c
  | .app f x => do
    match ← lift (shO τ f) with
    | [.con l] =>
      let xs ← lift (shO τ x)
      let s ← get
      let a ← lift (joinO (s.args.getD l none) (some xs))
      set { s with args := s.args.set l a }
      return s.res.getD l none
    | s => lift (.error ("a call of " ++ strs s))
  | .ite o c₁ c₂ => do
    lift (one "a condition" (← lift (shO τ o)))
    let a ← shC τ c₁
    let b ← shC τ c₂
    lift (joinO a b)
  | .case o n₁ n₂ c₁ c₂ => do
    match ← lift (shO τ o) with
    | .con 0 :: ws => shC (ws.take n₁ ++ τ) c₁
    | .con 1 :: ws => shC (ws.take n₂ ++ τ) c₂
    | .any :: ws =>
      let a ← shC (ws.take n₁ ++ τ) c₁
      let b ← shC (ws.take n₂ ++ τ) c₂
      lift (joinO a b)
    | s => lift (.error ("a case of " ++ strs s))
  | .mop _ os c => do
    tick
    for o in os do lift (one "an operand of a layer operator" (← lift (shO τ o)))
    shC (.any :: τ) c

/-- One pass over the main code and over every label that has been called. -/
def pass (tbl : Table) (main : WCode) (ρ : List Sh) : M (Option (List Sh)) := do
  modify fun s => { s with acc := 0 }
  let r ← shC ρ main
  for (l, isFix, c) in tbl.zipIdx.map (fun p => (p.2, p.1)) do
    match (← get).args.getD l none with
    | none => pure ()
    | some a =>
      let q ← shC (if isFix then a ++ [.con l] else a) c
      let s ← get
      let j ← lift (joinO (s.res.getD l none) q)
      set { s with res := s.res.set l j }
  return r

/-- Passes until nothing changes, f at most. -/
def rounds (tbl : Table) (main : WCode) (ρ : List Sh) : Nat → Nat → St → Except String (Nat × Option (List Sh) × St)
  | 0, _, _ => .error "no end"
  | f + 1, k, s => do
    let (r, s') ← (pass tbl main ρ).run s
    if s'.args = s.args ∧ s'.res = s.res then return (k + 1, r, s') else rounds tbl main ρ f (k + 1) s'

def start (tbl : Table) : St := ⟨tbl.map fun _ => none, tbl.map fun _ => none, 0⟩

def lenOk (tbl : Table) (main : WCode) (ρ : List Sh) : Bool :=
  match rounds tbl main ρ 1000 0 (start tbl) with
  | .ok _ => true
  | .error _ => false

/-- The loads, stores and operators that stand in a code. -/
def nodes : WCode → Nat
  | .ret _ => 0
  | .app _ _ => 0
  | .letE c₁ c₂ => nodes c₁ + nodes c₂
  | .load _ _ c => nodes c + 1
  | .store _ _ _ c => nodes c + 1
  | .ite _ c₁ c₂ => nodes c₁ + nodes c₂
  | .case _ _ _ c₁ c₂ => nodes c₁ + nodes c₂
  | .mop _ _ c => nodes c + 1

def say (what : String) (tbl : Table) (main : WCode) (ρ : List Sh) : String :=
  what ++ ", called with " ++ strs ρ ++ ": " ++ match rounds tbl main ρ 1000 0 (start tbl) with
  | .ok (k, r, s) => s!"YES after {k} passes; {tbl.length} labels, {(s.args.filter Option.isSome).length} called, {(s.args.filter fun a => match a with | some x => x.contains .len | none => false).length} of these with a length; {s.acc} of {nodes main + (tbl.map fun p => nodes p.2).sum} loads, stores and operators read; the result " ++ (match r with | some x => strs x | none => "none")
  | .error e => "NO: " ++ e


def Sh.lean : Sh → String
  | .len => ".len"
  | .con n => ".con " ++ toString n
  | .any => ".any"

def leans (s : Option (List Sh)) : String := match s with
  | some s => "[" ++ String.intercalate ", " (s.map Sh.lean) ++ "]"
  | none => "none"

def sig (tbl : Table) (main : WCode) (ρ : List Sh) : String := match rounds tbl main ρ 1000 0 (start tbl) with
  | .ok (_, r, s) => "SIG [" ++ String.intercalate ", " ((s.args.zip s.res).map fun p => "(" ++ leans p.1 ++ ", " ++ leans p.2 ++ ")") ++ "] MAIN " ++ leans r
  | .error e => "NO: " ++ e

#eval sig (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 [.any, .len, .any, .len]
#eval sig (lower2T Γp (eTyUp 4 2) []).2 (lower2T Γp (eTyUp 4 2) []).1 [.any, .len, .any, .len]

end Brownfield.LenSig
