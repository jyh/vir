/-
  row 1072: a probe, after bf-1418 (`ilen_ok` of S2B/RanUp.lean: maximum recursion depth, at 399:59, its only error). Three proofs of the same lemma over a copy of the same table, each judged alone. Nothing imports this file.
-/
import Brownfield.S2B.X86UpAny

namespace Brownfield.IlenProbe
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

/-- A: the text of bf-1418 with more room for recursion. -/
macro "arms" : tactic => `(tactic| all_goals first
    | omega
    | (split <;> omega)
    | (split <;> first | omega | (split <;> omega))
    | (rename_i e; have := eaLen_le e; omega)
    | (rename_i e _; have := eaLen_le e; omega)
    | (rename_i e _ _; have := eaLen_le e; omega))

set_option maxRecDepth 20000 in
theorem okA (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  unfold ilen
  split
  arms

/-- B: by the function's own cases. -/
theorem okB (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  fun_cases ilen o
  all_goals first
    | omega
    | (have := eaLen_le ‹Ea›; omega)

set_option maxRecDepth 20000 in
/-- C: B with more room. -/
theorem okC (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  fun_cases ilen o
  all_goals first
    | omega
    | (have := eaLen_le ‹Ea›; omega)

end Brownfield.IlenProbe

#print axioms Brownfield.IlenProbe.okA
#print axioms Brownfield.IlenProbe.okB
#print axioms Brownfield.IlenProbe.okC
