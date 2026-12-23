/-
  STATUS-vir row 1025: this file is CaresPaths.lean (row 1018) with three changes made by a script: the imports, the namespace, and
  the terms printed, now adler32_z's: first the PLAIN `--cap-var` term (`lower2T Γa (eTyA 1 100)`, the term `adler_x86_reaches`
  is about, printed by AdlerPaths.lean at bf-1219: a control on this printer), then the HARDENED `--cap-var --poison-join` term
  (`lower2T Γaj (eTyAj 1 100)`, the term `adler_x86j_reaches` is about). Each report is headed `TERM plain` / `TERM hardened`;
  `report`'s 2 entry words and 40 labels are AdlerPaths.lean's. Apart from those three and this paragraph, the text below is
  DnPaths.lean's.
  STATUS-vir row 1010, the first act (row 1009's printer, its last command pointed at dn_expand at en = src = space = 0): print dn_expand's compiled dispatcher, label by label, every path from a
  label's entry to a return or a call, with its price (StepsCheck's own `cost`), its tests, and the call's words in terms of the entry's words.
  Fourth version (row 1010, after bf-1237): what the printer does not follow is NAMED, `<…>`: an op with its operands, or `M{off}[idx]`, a
  loaded cell; it was `?`. Nothing it follows changes.
  A word `wI` is the entry's word I unchanged; `wI+c` / `wI-c` is it plus a constant through a 64-bit add/sub (mopA's forms); `wI+c*` came
  through a checked AOp, which StepsCheck's evalA does not follow (it reads top); `wI+c~32` is a 32-bit add/sub of a constant, which mopA
  does not follow either. `?` is unknown. Run from brownfield/ (logged-build.sh); probes/steps2/adler_claims.py reads its log.
  Second version (after bf-1228, which printed this file without the next two items): every test carries `@s`, the price at the
  `ite` with its own cost (chk2's check there is against the box BEFORE the test), and every load and store is printed in path
  order as `{LOAD cO idx=… base=… len=…}@s`: the capability's offset O in the environment, the index, the cap's two words. A load
  whose index is outside [0, len) faults (Word.lean's stepW), so a load bounds its index by its cap's length.
  Row 1010, after bf-1234: a letE whose first part is not a return (a call with a continuation) prints that first part's own paths,
  each line marked `|`; its continuation is not walked (its words start with the callee's answer, of unknown size).
-/
import Brownfield.StepsCheck
import Brownfield.FieldReads
import Brownfield.S2B.TypedAv
import Brownfield.S2B.TypedAvj
import VIRC.Lower2

namespace Brownfield.P1025
open VIRC VIRL1 VIRL2 Brownfield.NS Brownfield.S2BS

inductive SV
  | top
  | con (c : W)
  | lin (i : Nat) (c : W) (viaA : Bool)
  | tst (s : String)
  | nar (i : Nat) (c : Int)
  | opq (s : String)
  deriving Inhabited

def SV.show : SV → String
  | .top => "?"
  | .con c => s!"{c.toInt}"
  | .lin i c f => (if c = 0 then s!"w{i}" else if c.toInt < 0 then s!"w{i}{c.toInt}" else s!"w{i}+{c.toInt}") ++ (if f then "*" else "")
  | .tst s => s!"[{s}]"
  | .nar i c => s!"w{i}{if c < 0 then "" else "+"}{c}~32"
  | .opq s => s!"<{s}>"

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
  | _, _, _ => .opq s!"{u.show} {aopName op} {v.show}"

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
  | q, vs => .opq s!"{repr q} {String.intercalate ", " (vs.map SV.show)}"

def wordsS (ws : List SV) : String :=
  String.intercalate " " ((List.range ws.length).filterMap fun j =>
    match sv ws j with
    | .top => none
    | v => some s!"{j}:{v.show}")

/-- Third version (row 1010, after bf-1235): the walk carries the stack of continuations, as stepW does: `letE c₁ c₂` (cost 7) runs c₁ with
  (c₂, ρ) pushed, and a `ret o` with a frame on the stack (cost of the ret) runs c₂ with o's words ++ that frame's ρ. A first part that is more
  than a return is bracketed in the path as `LET{@s` … `}@s`. A load whose index is a NEGATIVE constant ends its path as FAULT (stepW: a load
  needs 0 ≤ i.toInt). A call with a frame on the stack is marked NON-TAIL (no checker takes one). -/
partial def walk (nt : Nat) (c : WCode) (k : List (WCode × List SV × Bool)) (ρ : List SV) (s : Nat) (ts : List String) : List String :=
  match c with
  | .ret o =>
    match k with
    | [] => [s!"  RET price {s + cost nt (.ret o)} | {String.intercalate " ; " ts.reverse}"]
    | (c₂, ρ', m) :: k' => walk nt c₂ k' (evalS ρ o ++ ρ') (s + cost nt (.ret o))
        (if m then s!"}@{s + cost nt (.ret o)}" :: ts else ts)
  | .letE c₁ c₂ =>
    let m := match c₁ with | .ret _ => false | _ => true
    walk nt c₁ ((c₂, ρ, m) :: k) ρ (s + cost nt c) (if m then s!"LET\{@{s + cost nt c}" :: ts else ts)
  | .load off i c' =>
    let iv := sv (evalS ρ i) 0
    let line := s!"\{LOAD c{off} idx={iv.show} base={(sv ρ off).show} len={(sv ρ (off + 1)).show}}@{s + cost nt c}"
    match iv with
    | .con v => if v.toInt < 0 then [s!"  FAULT price {s + cost nt c} | {String.intercalate " ; " (line :: ts).reverse}"]
                else walk nt c' k (.opq s!"M{off}[{iv.show}]" :: ρ) (s + cost nt c) (line :: ts)
    | _ => walk nt c' k (.opq s!"M{off}[{iv.show}]" :: ρ) (s + cost nt c) (line :: ts)
  | .store off i _ c' =>
    walk nt c' k (.top :: .top :: ρ) (s + cost nt c)
      (s!"\{STORE c{off} idx={(sv (evalS ρ i) 0).show} base={(sv ρ off).show} len={(sv ρ (off + 1)).show}}@{s + cost nt c}" :: ts)
  | .app f x =>
    let ws := evalS ρ x
    [s!"  {if k.isEmpty then "" else s!"NON-TAIL (depth {k.length}) "}CALL f={(sv (evalS ρ f) 0).show} to {(sv ws 0).show} price {s + cost nt c} | {String.intercalate " ; " ts.reverse}\n      words({ws.length}) {wordsS ws}"]
  | .ite o c₁ c₂ =>
    let t := sv (evalS ρ o) 0
    let s' := s + cost nt c
    match t with
    | .con v => if v = 1 then walk nt c₁ k ρ s' ts else if v = 0 then walk nt c₂ k ρ s' ts else [s!"  DEAD ite on {v.toInt}"]
    | _ => walk nt c₁ k ρ s' (s!"{t.show}@{s'}" :: ts) ++ walk nt c₂ k ρ s' (s!"NOT {t.show}@{s'}" :: ts)
  | .case .. => [s!"  REFUSED case, at price {s}"]
  | .mop q os c' => walk nt c' k (mopS q (evalS ρ (S3.catOf os)) :: ρ) (s + cost nt c) ts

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
      out := out ++ s!"LABEL {k}\n" ++ String.intercalate "\n" (walk nt body [] (entryS n 0 k) 0 []) ++ "\n"
    return out

end Brownfield.P1025

open Brownfield.P1025 VIRC Brownfield.S2BS in
#eval IO.println ("TERM plain\n" ++ report (lower2T Γa (eTyA 1 100) []).2 (lower2T Γa (eTyA 1 100) []).1 2 40)

open Brownfield.P1025 VIRC Brownfield.S2BS in
#eval IO.println ("TERM hardened\n" ++ report (lower2T Γaj (eTyAj 1 100) []).2 (lower2T Γaj (eTyAj 1 100) []).1 2 40)
