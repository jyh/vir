/-
  S4 for the router (PREDICTIONS-S4-ROUTER.md): the expected outcome of every test world, by running the Lean source program F with
  its own step function. For each line of S4_WORLDS (name, class, 87 cells) the world is one region of 87 cells at p = S4_REGION / 8,
  and the program is `instL 0 [.const (.cap p)] F`, the term of `K7.router_x86`'s statement.
    want     OVF, if the checked run (`stepFn₂C`) stops at a step whose arithmetic leaves the signed 64-bit range; else DONE, if the
             source run ends in `ret` of the capability p; else FAULT (the source run has no step)
    source   DONE or FAULT, by the unchecked source run (`stepFn₂`) alone
    r4       1 if sender and topic are in [0, 4), the premise of `K7.router_triple_x86_proved_p`
    code     the CODE cell at the point where the wanted run stops
    changed  every cell that differs there from the input, as cell:value
  Output: S4_OUT. The last line counts the worlds. The five inputs of `K7.five_exits` are compared with the file's first five worlds.
-/
import K7.RouterExits
import VIRL3.RouterTriple

open VIRL1 VIRL2 VIRC K5

namespace S4

def N : Nat := 87

/-- One region of 87 cells at p. -/
def world (p : Int) (c : Array Int) : Store :=
  ⟨(List.range N).foldl (fun h (i : Nat) => h.insert (p + ((i : Nat) : Int)) (c.getD i 0)) ∅, Finmap.singleton p N⟩

/-- Iterate a step function until it has no step; the number of steps too. -/
def iter (f : Tm₂ → Store → Option Config) : Nat → Nat → Config → Config × Nat
  | 0, n, c => (c, n)
  | k + 1, n, c => match f c.1 c.2 with
    | some c' => iter f k (n + 1) c'
    | none => (c, n)

def isDone (p : Int) (c : Config) : Bool :=
  match c.1 with
  | .ret a => match Atom.eval a with
    | some (.const (.cap q)) => decide (q = p)
    | _ => false
  | _ => false

def isRet : Tm₂ → Bool | .ret _ => true | _ => false

def cell (σ : Store) (a : Int) : Int := (σ.H.lookup a).getD 0

def changed (p : Int) (c : Array Int) (σ : Store) : String :=
  let l := (List.range N).filterMap fun (i : Nat) =>
    let v := cell σ (p + ((i : Nat) : Int))
    if v = c.getD i 0 then none else some s!"{i}:{v}"
  if l.isEmpty then "-" else ",".intercalate l

def env (k : String) : IO String := do
  match (← IO.getEnv k) with
  | some v => pure v
  | none => throw (IO.userError s!"{k} is not set")

def oracle : IO Unit := do
  let R ← match (← env "S4_REGION").toNat? with
    | some n => pure n
    | none => throw (IO.userError "S4_REGION is not a number")
  unless R % 8 = 0 do throw (IO.userError "S4_REGION is not a multiple of 8")
  let p : Int := ((R / 8 : Nat) : Int)
  let prog : Tm₂ := instL 0 [(Atom.const (.cap p) : Atom₂)] VIRL3.F
  let h ← IO.FS.Handle.mk (← env "S4_OUT") .write
  h.putStrLn "name\tclass\twant\tsource\tr4\tcode\tchanged"
  let mut n := 0
  let mut top := 0
  let mut five : List (Array Int) := []
  for l in (← IO.FS.lines (← env "S4_WORLDS")) do
    let [name, cls, cs] := l.splitOn "\t" | throw (IO.userError s!"bad line {n}")
    let c := ((cs.splitOn " ").filterMap String.toInt?).toArray
    unless c.size = N do throw (IO.userError s!"{name}: {c.size} cells")
    if n < 5 then five := five ++ [c]
    let σ := world p c
    unless σ.H.keys.card = N do throw (IO.userError s!"{name}: the store has {σ.H.keys.card} cells")
    let (s, ks) := iter stepFn₂ 400 0 (prog, σ)
    let (k, kk) := iter stepFn₂C 400 0 (prog, σ)
    unless (stepFn₂ s.1 s.2).isNone && (stepFn₂C k.1 k.2).isNone do throw (IO.userError s!"{name}: out of fuel")
    let source := if isDone p s then "DONE" else if isRet s.1 then "BADRET" else "FAULT"
    let want := if !headB k.1 then "OVF" else if isDone p k then "DONE" else if isRet k.1 then "BADRET" else "FAULT"
    if want != "OVF" && kk != ks then throw (IO.userError s!"{name}: the two runs differ")
    let f : Int → Int := fun a => cell σ a
    let (sv, tv) := (VIRL3.SvA f p, VIRL3.TvA f p)
    let r4 := decide (0 ≤ sv ∧ sv < 4 ∧ 0 ≤ tv ∧ tv < 4)
    h.putStrLn s!"{name}\t{cls}\t{want}\t{source}\t{if r4 then 1 else 0}\t{cell k.2 (p + 1)}\t{changed p c k.2}"
    n := n + 1
    top := max top ks
  -- the five inputs of `K7.five_exits`, cell for cell, at base 0
  let W := [K7.wTrunc, K7.wMagic, K7.wAcl, K7.wRate, K7.wEmit]
  let same := (W.zip five).all fun (σ, c) => (List.range N).all fun (i : Nat) => σ.H.lookup ((i : Nat) : Int) == some (c.getD i 0)
  h.putStrLn s!"END\t{n}"
  let m := (lower2T [tcap] VIRL3.F []).1
  IO.println s!"S4-ORACLE worlds {n} p {p} steps-max {top} five-exits-inputs-equal {same}"
  IO.println s!"S4-ROOM envM {S3.envM m 2} frD {S3.frD m} needW {S3.needW m} table {(lower2T [tcap] VIRL3.F []).2.length}"

end S4

#eval S4.oracle
