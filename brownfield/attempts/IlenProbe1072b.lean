/-
  row 1072: a second probe for `ilen_ok` (S2B/RanUp.lean). bf-1421: more room for recursion does not help, by `split` or by `fun_cases`. X1 to X4 look for what loops; D and E are proofs in which `omega` does not see the match. Nothing imports this file; X1 and X2 end in `sorry` on purpose.
-/
import Brownfield.S2B.X86UpAny

namespace Brownfield.IlenProbeB
open X86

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

theorem eaLen_le (e : Ea) : eaLen e ≤ 7 := by
  unfold eaLen
  split
  · omega
  · repeat' split
    all_goals omega

-- X1: the split alone.
example (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  unfold ilen
  split
  all_goals sorry

-- X2: the function's cases alone.
example (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  fun_cases ilen o
  all_goals sorry

-- X3: omega at an `if` on a test of a word.
example (v : BitVec 64) : 1 ≤ (if i32 v then 7 else 10) ∧ (if i32 v then 7 else 10) ≤ 15 := by
  omega

-- X4: omega behind the split of that `if`.
example (v : BitVec 64) : 1 ≤ (if i32 v then 7 else 10) ∧ (if i32 v then 7 else 10) ≤ 15 := by
  split <;> omega

theorem ok_ite {c : Prop} [Decidable c] {a b : Nat} (ha : 1 ≤ a ∧ a ≤ 15) (hb : 1 ≤ b ∧ b ≤ 15) : 1 ≤ (if c then a else b) ∧ (if c then a else b) ≤ 15 := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem ok_ea (e : Ea) : 1 ≤ 2 + eaLen e ∧ 2 + eaLen e ≤ 15 := by
  have := eaLen_le e
  omega

-- D
theorem okD (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  unfold ilen
  split
  all_goals repeat' first
    | exact ⟨by decide, by decide⟩
    | exact ok_ea _
    | apply ok_ite

-- E
theorem okE (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  fun_cases ilen o
  all_goals repeat' first
    | exact ⟨by decide, by decide⟩
    | exact ok_ea _
    | apply ok_ite

end Brownfield.IlenProbeB

#print axioms Brownfield.IlenProbeB.okD
#print axioms Brownfield.IlenProbeB.okE
