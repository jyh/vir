/-
  row 1083 (PREDICTIONS-S4-CARES.md): print two programs, as EmitSudo.lean does for sudo's loop. One run prints both:
    plain     the program of `cares_p1_x86_value_tight` (S2B/X86TightEv.lean): the name writer of c-ares 1.11.0, unchecked
    chk       the same term with the compiler's bounds checks (`lower3`)
  The writer has no argument but its two pointers, so there is one program of each kind and no field to patch. S4_OUT is the beginning of the two names; `.plain` and `.chk` follow.
  From `base` to `flat` the text is EmitSudo.lean's, copied by a script.
-/
import Brownfield.S2B.X86TightEv

open VIRC VIRL1 VIRL2 X86 S3 Brownfield.S2BS Brownfield.S2BE

namespace S4C

def low := lower2T Γw eTyW []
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
  let chk := which == "chk"
  let p := (lower3B chk ilen low.2 low.1 base).code
  let h ← IO.FS.Handle.mk ((← envS "S4_OUT") ++ "." ++ which) .write
  for (a, i) in p do h.putStrLn s!"P\t{a.toNat}\t{i.len}\t{text i.op}\t{flat (toString (repr i.op))}"
  let C := ctxOfB chk ilen low.2 low.1 base
  let n := bytes C (allCode C low.2 low.1)
  h.putStrLn s!"END\t{p.length}\t{n}"
  IO.println s!"S4-CARES {which} instructions {p.length} bytes {n} table {low.2.length} needW {needW low.1} {low.2.map (fun x => needW x.2)}"

end S4C

#eval S4C.one "plain"
#eval S4C.one "chk"
