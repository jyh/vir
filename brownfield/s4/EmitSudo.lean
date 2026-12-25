/-
  STATUS-vir row 987 (PREDICTIONS-S4-SUDO.md): print four programs, as EmitCrc.lean does for crc32_z. One run prints all four:
    fixed     the program of `unesc_x86` (S2B/X86Uv.lean:51): sudo 1.9.5p2's loop, unchecked
    fixedj    the program of `unesc_x86j_out` (S2B/X86OutUj.lean:15): the same loop, hardened; that theorem gives the buffer's cells
    orig      the program of `unesc_p1_x86_value` (S2B/X86Up.lean:51): sudo 1.9.5p1's loop, unchecked
    origchk   the same term with the compiler's bounds checks (`lower3`)
  The two arguments are size and k. S4_OUT and S4_DIFF are the beginnings of four names each, `.fixed` and so on follow; S4_PAIRS is EmitCrc.lean's, and there is no table of lengths.
-/
import Brownfield.S2B.X86Uv
import Brownfield.S2B.X86Up
import Brownfield.S2B.X86OutUj

open VIRC VIRL1 VIRL2 X86 S3 Brownfield.S2BS Brownfield.S2BE

namespace S4B

/-- The word program at (size, k). -/
def low (which : String) (size k : Int) :=
  if which == "fixed" then lower2T Γu (eTyU size k) [] else if which == "fixedj" then lower2T Γuj (eTyUj size k) [] else lower2T Γp (eTyUp size k) []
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

def shT : ShiftKind → String | .shl => "shl" | .shr => "shr" | .sar => "sar"

def ccT (c : Cc) : String := ((toString (repr c)).splitOn ".").getLastD "?"

def low8 : GPR → String | .rax => "al" | .rcx => "cl" | .rdx => "dl" | .rbx => "bl" | _ => "?"

/-- Assembler text (Intel syntax). `?` marks a form this printer does not know; the assembler refuses it. -/
def text : X86.Op → String
  | .mov .q (.reg .rax false) (.imm v) => s!"movabs rax, {v.toInt}"
  | .mov .q d s => s!"mov {opT d}, {opT s}"
  | .bin k .q d s => s!"{binT k} {opT d}, {opT s}"
  | .shift k .q d .cl => s!"{shT k} {opT d}, cl"
  | .shift k .q d (.imm8 v) => s!"{shT k} {opT d}, {v.toNat}"
  | .setcc c (.reg r false) => s!"set{ccT c} {low8 r}"
  | .lea .q d e => s!"lea {rg d}, {eaT e}"
  | .push .q s => s!"push {opT s}"
  | .pop .q d => s!"pop {opT d}"
  | .ret => "ret"
  | .jcc c d => s!"!jcc {ccT c} {d.toInt}"
  | .jmp (.rel d) => s!"!jmp {d.toInt}"
  | .call (.rel d) => s!"!call {d.toInt}"
  | _ => "?"

/-! The lengths that clang's encoding has, worked out here: a look-up by text, as EmitCrc.lean has it, takes most of the run's time on 58,477 instructions.
    asm.py compares every one of them with the bytes that clang gives. -/

def i8 (v : BitVec 64) : Bool := -128 ≤ v.toInt && v.toInt ≤ 127
def i32 (v : BitVec 64) : Bool := -2147483648 ≤ v.toInt && v.toInt ≤ 2147483647

/-- ModRM, SIB and displacement. -/
def eaLen (e : Ea) : Nat :=
  match e.base with
  | none => 6
  | some b => 1 + (if e.index.isSome || b = .rsp || b = .r12 then 1 else 0) +
      (if e.disp = 0 && b ≠ .rbp && b ≠ .r13 then 0 else if i8 e.disp then 1 else 4)

def hi (r : GPR) : Bool := [GPR.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].contains r

def ilen : X86.Op → Nat
  | .mov .q (.reg .rax false) (.imm _) => 10
  | .mov .q (.reg _ _) (.imm v) => if i32 v then 7 else 10
  | .mov .q (.reg _ _) (.reg _ _) => 3
  | .mov .q (.reg _ _) (.mem e) | .mov .q (.mem e) (.reg _ _) => 2 + eaLen e
  | .bin _ .q (.reg _ _) (.reg _ _) => 3
  | .bin _ .q (.reg r _) (.imm v) => if i8 v then 4 else if r = .rax then 6 else 7
  | .shift _ .q _ .cl => 3
  | .shift _ .q _ (.imm8 v) => if v = 1 then 3 else 4
  | .setcc _ _ => 3
  | .lea .q _ e => 2 + eaLen e
  | .push .q (.reg r _) | .pop .q (.reg r _) => if hi r then 2 else 1
  | .ret => 1
  | .jcc _ _ => 6
  | .jmp _ | .call _ => 5
  | _ => 1

/-- One line: every white space character becomes a blank. -/
def flat (s : String) : String := String.ofList (s.toList.map fun c => if c.isWhitespace then ' ' else c)

def envS (k : String) : IO String := do
  match (← IO.getEnv k) with
  | some v => pure v
  | none => throw (IO.userError s!"{k} is not set")

def one (which : String) : IO Unit := do
  let low := low which
  let chk := which == "origchk"
  let mut pairs : List (Int × Int) := []
  for l in (← IO.FS.lines (← envS "S4_PAIRS")) do
    let [a, b] := (l.splitOn "\t").filterMap String.toInt? | throw (IO.userError s!"bad pair {l}")
    unless inRange a && inRange b && a ≥ 0 && b ≥ 0 do throw (IO.userError s!"out of range {l}")
    pairs := (a, b) :: pairs
  let (c0, n0) :: rest := pairs.reverse | throw (IO.userError "no pair")
  let prog (a b : Int) := (lower3B chk ilen (low a b).2 (low a b).1 base).code
  let p0 := prog c0 n0
  let h ← IO.FS.Handle.mk ((← envS "S4_OUT") ++ "." ++ which) .write
  for (a, i) in p0 do h.putStrLn s!"P\t{a.toNat}\t{i.len}\t{text i.op}\t{flat (toString (repr i.op))}"
  let C := ctxOfB chk ilen (low c0 n0).2 (low c0 n0).1 base
  h.putStrLn s!"END\t{p0.length}\t{bytes C (allCode C (low c0 n0).2 (low c0 n0).1)}"
  let d ← IO.FS.Handle.mk ((← envS "S4_DIFF") ++ "." ++ which) .write
  let mut most := 0
  let one (x : Int × Int) : Except String (Nat × String) :=
    let q := prog x.1 x.2
    if q.length ≠ p0.length then .error s!"another length at {x.1} {x.2}" else
      let df := (p0.zip q).filter fun x => x.1.1 ≠ x.2.1 || x.1.2.len ≠ x.2.2.len || x.1.2.op ≠ x.2.2.op
      .ok (df.length, s!"{x.1}\t{x.2}" ++ String.join (df.map fun x => s!"\t{x.1.1.toNat}|{x.2.1.toNat}|{x.2.2.len}|{text x.2.2.op}"))
  -- twelve tasks, one for every twelfth pair
  let all := ((c0, n0) :: rest).toArray
  let ts := (List.range 12).map fun k => Task.spawn fun _ => ((List.range all.size).filter (· % 12 = k)).map fun i => (i, one all[i]!)
  let mut res : Array (Except String (Nat × String)) := Array.replicate all.size (.error "missing")
  for t in ts do for (i, r) in t.get do res := res.set! i r
  for r in res do
    match r with
    | .error e => throw (IO.userError e)
    | .ok (n, l) => most := max most n; d.putStrLn l
  IO.println s!"S4-SUDO {which} instructions {p0.length} bytes {bytes C (allCode C (low c0 n0).2 (low c0 n0).1)} table {(low c0 n0).2.length} needW {needW (low c0 n0).1} {(low c0 n0).2.map (fun x => needW x.2)} pairs {rest.length + 1} most-differences {most}"

end S4B

#eval S4B.one "fixed"
#eval S4B.one "fixedj"
#eval S4B.one "orig"
#eval S4B.one "origchk"
