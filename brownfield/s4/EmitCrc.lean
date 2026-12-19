/-
  STATUS-vir row 986 (PREDICTIONS-S4-CRC32.md): print the program of `crc32_x86` (S2B/X86Cv.lean:40), one line per instruction, as s4/Emit.lean on master does
  for the other programs: address, length, assembler text, and Lean's own `repr` of the instruction.
  `mov rax, imm` is always the 10-byte form (movabs), so that no length depends on crc or len: two programs then have one layout.
  Environment: S4_TABLE (the lengths by text; absent in the first pass), S4_OUT, S4_PAIRS (lines crc TAB len: the pairs that the test uses), S4_DIFF (out: for each
  pair, the instructions that are not the first program's). The first program is the one of the first pair.
-/
import Brownfield.S2B.X86Cv

open VIRC VIRL1 VIRL2 X86 S3 Brownfield.S2BT Brownfield.S2BE

namespace S4B

/-- The program of the theorem, unchecked, at (crc, len). -/
def low (crc len : Int) := lower2T Γc (eTy crc len) []
def base : W := 0x200000000000

def rg (r : GPR) : String := ((toString (repr r)).splitOn ".").getLastD "?"

def scaleN : Scale → Nat | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8

/-- `base + index*scale + disp`, the displacement signed. -/
def eaT (e : Ea) : String :=
  let parts := (match e.base with | some b => [rg b] | none => []) ++
    (match e.index with | some i => [s!"{rg i}*{scaleN e.scale}"] | none => [])
  let d := e.disp.toInt
  let ds := if d < 0 then s!" - {-d}" else s!" + {d}"
  if e.ripRel || e.seg.isSome then "?" else s!"[{" + ".intercalate parts}{ds}]"

def opT : Operand → String
  | .reg r false => rg r
  | .reg _ true => "?"
  | .mem e => "qword ptr " ++ eaT e
  | .imm v => toString v.toInt

def binT : BinKind → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor" | .cmp => "cmp" | .test => "test" | _ => "?"

def ccT (c : Cc) : String := ((toString (repr c)).splitOn ".").getLastD "?"

def low8 : GPR → String | .rax => "al" | .rcx => "cl" | .rdx => "dl" | .rbx => "bl" | _ => "?"

/-- Assembler text (Intel syntax). `?` marks a form this printer does not know; the assembler refuses it. -/
def text : X86.Op → String
  | .mov .q (.reg .rax false) (.imm v) => s!"movabs rax, {v.toInt}"
  | .mov .q d s => s!"mov {opT d}, {opT s}"
  | .bin k .q d s => s!"{binT k} {opT d}, {opT s}"
  | .shift .shr .q d .cl => s!"shr {opT d}, cl"
  | .setcc c (.reg r false) => s!"set{ccT c} {low8 r}"
  | .lea .q d e => s!"lea {rg d}, {eaT e}"
  | .push .q s => s!"push {opT s}"
  | .pop .q d => s!"pop {opT d}"
  | .ret => "ret"
  | .jcc c d => s!"!jcc {ccT c} {d.toInt}"
  | .jmp (.rel d) => s!"!jmp {d.toInt}"
  | .call (.rel d) => s!"!call {d.toInt}"
  | _ => "?"

/-- One line: every white space character becomes a blank. -/
def flat (s : String) : String := String.ofList (s.toList.map fun c => if c.isWhitespace then ' ' else c)

def envS (k : String) : IO String := do
  match (← IO.getEnv k) with
  | some v => pure v
  | none => throw (IO.userError s!"{k} is not set")

def main : IO Unit := do
  let mut tab : Std.HashMap String Nat := {}
  if let some f ← IO.getEnv "S4_TABLE" then
    for l in (← IO.FS.lines f) do
      if let [t, n] := l.splitOn "\t" then tab := tab.insert t (n.toNat?.getD 0)
  let tb := tab
  let ilen : X86.Op → Nat := fun
    | .mov .q (.reg .rax false) (.imm _) => 10
    | o => max 1 (tb.getD (text o) 1)
  let mut pairs : List (Int × Int) := []
  for l in (← IO.FS.lines (← envS "S4_PAIRS")) do
    let [a, b] := (l.splitOn "\t").filterMap String.toInt? | throw (IO.userError s!"bad pair {l}")
    unless inRange a && inRange b && a ≥ 0 && b ≥ 0 do throw (IO.userError s!"out of range {l}")
    pairs := (a, b) :: pairs
  let (c0, n0) :: rest := pairs.reverse | throw (IO.userError "no pair")
  let prog (a b : Int) := (lower3u ilen (low a b).2 (low a b).1 base).code
  let p0 := prog c0 n0
  let h ← IO.FS.Handle.mk (← envS "S4_OUT") .write
  for (a, i) in p0 do h.putStrLn s!"P\t{a.toNat}\t{i.len}\t{text i.op}\t{flat (toString (repr i.op))}"
  let C := ctxOfU ilen (low c0 n0).2 (low c0 n0).1 base
  h.putStrLn s!"END\t{p0.length}\t{bytes C (allCode C (low c0 n0).2 (low c0 n0).1)}"
  let d ← IO.FS.Handle.mk (← envS "S4_DIFF") .write
  let mut most := 0
  let one (x : Int × Int) : Except String (Nat × String) :=
    let q := prog x.1 x.2
    if q.length ≠ p0.length then .error s!"another length at {x.1} {x.2}" else
      let df := (p0.zip q).filter fun x => x.1.1 ≠ x.2.1 || x.1.2.len ≠ x.2.2.len || x.1.2.op ≠ x.2.2.op
      .ok (df.length, s!"{x.1}\t{x.2}" ++ String.join (df.map fun x => s!"\t{x.1.1.toNat}|{x.2.1.toNat}|{x.2.2.len}|{text x.2.2.op}"))
  -- eight tasks, one for every eighth pair
  let all := ((c0, n0) :: rest).toArray
  let ts := (List.range 8).map fun k => Task.spawn fun _ => ((List.range all.size).filter (· % 8 = k)).map fun i => (i, one all[i]!)
  let mut res : Array (Except String (Nat × String)) := Array.replicate all.size (.error "missing")
  for t in ts do for (i, r) in t.get do res := res.set! i r
  for r in res do
    match r with
    | .error e => throw (IO.userError e)
    | .ok (n, l) => most := max most n; d.putStrLn l
  IO.println s!"S4-CRC instructions {p0.length} bytes {bytes C (allCode C (low c0 n0).2 (low c0 n0).1)} table {(low c0 n0).2.length} needW {needW (low c0 n0).1} {(low c0 n0).2.map (fun x => needW x.2)} pairs {rest.length + 1} most-differences {most}"

end S4B

#eval S4B.main
