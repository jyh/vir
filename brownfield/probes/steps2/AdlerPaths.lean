/-
  STATUS-vir row 996 (PREDICTIONS-STEPS-ADLER), the first act: print adler32_z's compiled dispatcher, label by label, every path from a
  label's entry to a return or a call, with its price (StepsCheck's own `cost`), its tests, and the call's words in terms of the entry's words.
  A word `wI` is the entry's word I unchanged; `wI+c` / `wI-c` is it plus a constant through a 64-bit add/sub (mopA's forms); `wI+c*` came
  through a checked AOp, which StepsCheck's evalA does not follow (it reads top); `wI+c~32` is a 32-bit add/sub of a constant, which mopA
  does not follow either. `?` is unknown. Run from brownfield/ (logged-build.sh); probes/steps2/adler_claims.py reads its log.
  First built as ScratchP996.lean at the brownfield root (bf-1215 to bf-1218); this copy differs from bf-1218's in this comment only.
-/
import Brownfield.StepsCheck
import Brownfield.FieldReads
import Brownfield.S2B.TypedAv
import VIRC.Lower2

namespace Brownfield.P996
open VIRC VIRL1 VIRL2 Brownfield.NS Brownfield.S2BS

inductive SV
  | top
  | con (c : W)
  | lin (i : Nat) (c : W) (viaA : Bool)
  | tst (s : String)
  | nar (i : Nat) (c : Int)
  deriving Inhabited

def SV.show : SV → String
  | .top => "?"
  | .con c => s!"{c.toInt}"
  | .lin i c f => (if c = 0 then s!"w{i}" else if c.toInt < 0 then s!"w{i}{c.toInt}" else s!"w{i}+{c.toInt}") ++ (if f then "*" else "")
  | .tst s => s!"[{s}]"
  | .nar i c => s!"w{i}{if c < 0 then "" else "+"}{c}~32"

def sv (l : List SV) (i : Nat) : SV := l.getD i .top

def notS : SV → SV
  | .con c => .con (1 - c)
  | .tst s => .tst s!"!({s})"
  | _ => .top

def aopName : AOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .lt => "<s" | .le => "<=s" | .eq => "==" | .max => "max" | .band => "&" | .bor => "|"

def arithS (op : AOp) (u v : SV) : SV :=
  match op, u, v with
  | .eq, .con a, .con b => .con (boolW (decide (a = b)))
  | .add, .lin i c _, .con d => .lin i (c + d) true
  | .add, .con d, .lin i c _ => .lin i (c + d) true
  | .sub, .lin i c _, .con d => .lin i (c - d) true
  | .lt, _, _ => .tst s!"{u.show} {aopName op} {v.show}"
  | .le, _, _ => .tst s!"{u.show} {aopName op} {v.show}"
  | .eq, _, _ => .tst s!"{u.show} {aopName op} {v.show}"
  | _, _, _ => .top

def evalS (ρ : List SV) : WOpd → List SV
  | .slice off len => (ρ.drop off).take len
  | .imm ws => ws.map .con
  | .arith op a b => [arithS op (sv (evalS ρ a) 0) (sv (evalS ρ b) 0)]
  | .bnot a => [notS (sv (evalS ρ a) 0)]
  | .cat a b => evalS ρ a ++ evalS ρ b
  | .take n a => (evalS ρ a).take n
  | .drop n a => (evalS ρ a).drop n
  | .tag t pad a => .con t :: evalS ρ a ++ List.replicate pad (.con 0)

def mopS (q : VIRL2.MOp) (vs : List SV) : SV :=
  match q, vs with
  | .bin .add .w64, [.lin i c f, .con d] => .lin i (c + d) f
  | .bin .sub .w64, [.lin i c f, .con d] => .lin i (c - d) f
  | .bin .sub .w32, [.lin i c _, .con d] => .nar i (c.toInt - d.toInt)
  | .bin .sub .w32, [.nar i c, .con d] => .nar i (c - d.toInt)
  | .bin .add .w32, [.lin i c _, .con d] => .nar i (c.toInt + d.toInt)
  | .bin .add .w32, [.nar i c, .con d] => .nar i (c + d.toInt)
  | .ofInt .w64, [.con c] => .con c
  | .cmp o w, [u, v] => .tst s!"{u.show} {repr o}.{repr w} {v.show}"
  | _, _ => .top

def wordsS (ws : List SV) : String :=
  String.intercalate " " ((List.range ws.length).filterMap fun j =>
    match sv ws j with
    | .top => none
    | v => some s!"{j}:{v.show}")

partial def walk (nt : Nat) (c : WCode) (ρ : List SV) (s : Nat) (ts : List String) : List String :=
  match c with
  | .ret o => [s!"  RET price {s + cost nt (.ret o)} | {String.intercalate " ; " ts.reverse}"]
  | .letE c₁ c₂ =>
    match c₁ with
    | .ret o => walk nt c₂ (evalS ρ o ++ ρ) (s + (7 + cost nt (.ret o))) ts
    | _ => [s!"  REFUSED letE with a non-return first part, at price {s}"]
  | .load _ _ k => walk nt k (.top :: ρ) (s + cost nt c) ts
  | .store _ _ _ k => walk nt k (.top :: .top :: ρ) (s + cost nt c) ts
  | .app f x =>
    let ws := evalS ρ x
    [s!"  CALL f={(sv (evalS ρ f) 0).show} to {(sv ws 0).show} price {s + cost nt c} | {String.intercalate " ; " ts.reverse}\n      words({ws.length}) {wordsS ws}"]
  | .ite o c₁ c₂ =>
    let t := sv (evalS ρ o) 0
    let s' := s + cost nt c
    match t with
    | .con v => if v = 1 then walk nt c₁ ρ s' ts else if v = 0 then walk nt c₂ ρ s' ts else [s!"  DEAD ite on {v.toInt}"]
    | _ => walk nt c₁ ρ s' (t.show :: ts) ++ walk nt c₂ ρ s' (s!"NOT {t.show}" :: ts)
  | .case .. => [s!"  REFUSED case, at price {s}"]
  | .mop q os k => walk nt k (mopS q (evalS ρ (S3.catOf os)) :: ρ) (s + cost nt c) ts

def entryS (n idx k : Nat) : List SV :=
  (List.range n).map (fun i => if i = 0 then .con (BitVec.ofNat 64 k) else .lin i 0 false) ++ [.con (BitVec.ofNat 64 idx)]

partial def leadS (nt : Nat) : WCode → List SV → Nat → String × Nat
  | .letE c₁ c₂, ρ, s =>
    match c₁ with
    | .ret o => leadS nt c₂ (evalS ρ o ++ ρ) (s + (7 + cost nt (.ret o)))
    | _ => ("lead: letE refused", 0)
  | .load off i c, ρ, s => leadS nt c (.top :: ρ) (s + cost nt (.load off i c))
  | .mop q os c, ρ, s => leadS nt c (mopS q (evalS ρ (S3.catOf os)) :: ρ) (s + cost nt (.mop q os c))
  | .app f x, ρ, s => (s!"MAIN: price {s + cost nt (.app f x)} f={(sv (evalS ρ f) 0).show} words({(evalS ρ x).length}) {wordsS (evalS ρ x)}", (evalS ρ x).length)
  | _, _, _ => ("lead: a test or a store before the first call", 0)

def report (tbl : List (Bool × WCode)) (main : WCode) (n₀ nlab : Nat) : String := Id.run do
  let nt := tbl.length
  let (ls, n) := leadS nt main ((List.range n₀).map fun i => .lin (100 + i) 0 false) 0
  let mut out := s!"table length nt={nt}; " ++ ls ++ "\n"
  match tbl[0]? with
  | none => return out ++ "no dispatcher"
  | some (_, body) =>
    for k in List.range nlab do
      out := out ++ s!"LABEL {k}\n" ++ String.intercalate "\n" (walk nt body (entryS n 0 k) 0 []) ++ "\n"
    return out

end Brownfield.P996

open Brownfield.P996 VIRC Brownfield.S2BS in
#eval IO.println (report (lower2T Γa (eTyA 1 100) []).2 (lower2T Γa (eTyA 1 100) []).1 2 40)
