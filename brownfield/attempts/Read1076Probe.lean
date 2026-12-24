/-
  row 1076: the non-author read of rows 1074 and 1075. Written before its build. Nothing imports this file.
  What the read asks of the statements, put as theorems:
  1. `null_iff_room`: on the domain, NULL is the answer if and only if the room runs out (`size` less than the text). Both pages say so in words.
  2. `ran_missing`, `ranj_missing`: a closed call at the machine with an argument missing and the room running out first, for each program. The published closed calls both have their one argument.
  3. `ran_size0`: a `size` of 0 with a buffer that has cells: NULL and nothing written. The theorem covers it; what it leaves out is a buffer of no cell.
  4. `low_same`, `prog_fixed`, `prog_fixedj`: the programs that s4/EmitSudo.lean prints as `fixed` and `fixedj`. `p2v_prog` and `p2j_prog` copy the text of `low` into a file with other `open` lines, and a name there could mean another thing.
     Here EmitSudo.lean's text stands under its own `open` line, copied by a script, and the two functions are compared by the kernel.
  PREDICTED: all are green, with no block run again. The likeliest to fail is 4, if one of the names is another one.
-/
import Brownfield.S2B.RanArgs
import Brownfield.S2B.X86Uv
import Brownfield.S2B.X86Up
import Brownfield.S2B.X86OutUj

namespace Brownfield.R1076
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE
open Brownfield.SP2 (Safe)
open Brownfield.S2BRan (cpu0 called0)
open Brownfield

theorem null_iff_room {S : List Nat} {dn : Bool} {D Lu : Nat} (h : Safe S dn D Lu) : ¬ (dn = true ∧ S.length ≤ D) ↔ D < S.length := by
  constructor
  · intro hn
    rcases h with ⟨hd, -⟩ | ⟨h1, -⟩
    · exact Nat.lt_of_not_le fun hle => hn ⟨hd, hle⟩
    · exact h1
  · rintro h1 ⟨-, h2⟩
    omega

/-- `from` is `\` NUL `a` NUL, two arguments; k is 3 and `size` 3. The text of the two is `\` space `a` space, and the third is not there: NULL, with three cells written and the fourth as it was. -/
theorem ran_missing : ∃ n, (X86.runP (S2BRanV.PR S2BRan.S4.ilen 3 3) n cpu0).rip = 0x500000 ∧ (X86.runP (S2BRanV.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (S2BRanV.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200120000000 8 = 0 ∧ (X86.runP (S2BRanV.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001000 8 = 92 ∧
    (X86.runP (S2BRanV.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001008 8 = 32 ∧ (X86.runP (S2BRanV.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001010 8 = 97 ∧
    (X86.runP (S2BRanV.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001018 8 = cpu0.mem.readN 0x200300001018 8 := by
  obtain ⟨n, -, h2, -, h4, h5, -, hc, hr, -⟩ := S2BRanV.p2_ran S2BRan.S4.ilen_ok 3 3 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 4 (by decide) (by decide) [92, 32, 97, 32] false (by decide) (.inr ⟨by decide, by decide⟩) (by decide) called0
  exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hr 3 (by decide) (by decide)⟩

theorem ranj_missing : ∃ n, (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 3 3) n cpu0).rip = 0x500000 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200120000000 8 = 0 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001000 8 = 92 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001008 8 = 32 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001010 8 = 97 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 3 3) n cpu0).mem.readN 0x200300001018 8 = cpu0.mem.readN 0x200300001018 8 := by
  obtain ⟨n, -, h2, -, h4, h5, -, hc, hr, -⟩ := S2BRanVJ.p2j_ran S2BRan.S4.ilen_ok 3 3 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 4 (by decide) (by decide) [92, 32, 97, 32] false (by decide) (.inr ⟨by decide, by decide⟩) (by decide) called0
  exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hr 3 (by decide) (by decide)⟩

/-- `size` 0, the same machine: NULL, and the four cells are as they were. -/
theorem ran_size0 : ∃ n, (X86.runP (S2BRanV.PR S2BRan.S4.ilen 0 1) n cpu0).rip = 0x500000 ∧ (X86.runP (S2BRanV.PR S2BRan.S4.ilen 0 1) n cpu0).mem.readN 0x200120000000 8 = 0 ∧
    ∀ i : Nat, i < 4 → (X86.runP (S2BRanV.PR S2BRan.S4.ilen 0 1) n cpu0).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = cpu0.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  obtain ⟨n, -, h2, -, -, h5, -, -, hr, -⟩ := S2BRanV.p2_ran S2BRan.S4.ilen_ok 0 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 4 (by decide) (by decide) [92, 32] true (by decide) (.inr ⟨by decide, by decide⟩) (by decide) called0
  exact ⟨n, h2, h5, fun i hi => hr i (Nat.zero_le i) hi⟩

end Brownfield.R1076

/-! ## 4. EmitSudo.lean's text, copied by a script -/

section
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

end S4B
end

namespace Brownfield.R1076

theorem low_same : S4B.low = S2BRanV.S4E.low := rfl

theorem ilen_same : S4B.ilen = S2BRan.S4.ilen := rfl

theorem base_same : S4B.base = S2BRan.base := rfl

/-- The left side is what EmitSudo.lean's `prog` prints as `fixed`: there `chk` is false. -/
theorem prog_fixed (size k : Int) : S3.lower3B false S4B.ilen (S4B.low "fixed" size k).2 (S4B.low "fixed" size k).1 S4B.base = S2BRanV.PR S2BRan.S4.ilen size k := by
  rw [low_same, ilen_same, base_same]
  exact S2BRanV.p2v_prog size k

theorem prog_fixedj (size k : Int) : S3.lower3B false S4B.ilen (S4B.low "fixedj" size k).2 (S4B.low "fixedj" size k).1 S4B.base = S2BRanVJ.PR S2BRan.S4.ilen size k := by
  rw [low_same, ilen_same, base_same]
  exact S2BRanVJ.p2j_prog size k

end Brownfield.R1076

#print axioms Brownfield.R1076.null_iff_room
#print axioms Brownfield.R1076.ran_missing
#print axioms Brownfield.R1076.ranj_missing
#print axioms Brownfield.R1076.ran_size0
#print axioms Brownfield.R1076.low_same
#print axioms Brownfield.R1076.prog_fixed
#print axioms Brownfield.R1076.prog_fixedj
