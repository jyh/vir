/-
  Row 1140 (PREDICTIONS-CARES-CODE-AT): THE THREE CODES OF THE TWO PASSES ARE NOT EMPTY, AND THE RANGE THEOREMS OF TwoPassCode.lean HAVE INSTANCES.
  TwoPassCode.lean's `PKr_range`, `PRu_range`, `PR_range` and `codes_apart` are implications over an address WITH an instruction; nothing there says that a program has one.
  Here, for a table of lengths with every length from 1 to 15 (s4/'s is one: `S2BRan.S4.ilen_ok`):
  - `_at_base`: each of the three programs has, AT ITS BASE, the first instruction of the entry stub (`stub0`: the driver's `rsp` is stored at `[rbx + 8]`), with the table's length for it.
    By the placement lemma of the lowering (`S3.lower3_placed`) and the bound on the size of the code; the list of instructions is not built.
  - `_under_base`: one byte under its base a program has NO instruction (the range theorem, used on an address).
  - `writers_none_at_count_base`, `count_none_at_writers_base`: `codes_apart` at an address: at the count's base no writer has an instruction, and at the writers' base the count has none.
  - `_at_base_closed`: at s4/'s table the length is 4. The three `example`s: each range theorem at its program's own base.
  What it does NOT say: any instruction but the first of the stub (not the second, not one of main); the size of any code; that a run starts at the base or fetches this instruction;
  that the encoded bytes of the instruction are 4 (4 is the table's number, the table is s4/'s own); anything of the two writers against each other (they stand at the same base); one image with both codes.
-/
import Brownfield.S2B.TwoPassCode

namespace Brownfield.S2BTwo

/-- The first instruction of the entry stub of every program that the lowering builds: `mov [rbx + 8], rsp` (the driver's `rsp` is saved). -/
def stub0 : X86.Op := .mov .q (.mem { base := some .rbx, disp := 8 }) (.reg .rsp)

/-- **The count has the stub's first instruction at 0x200080000000.** -/
theorem PKr_at_base {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    (S2BRanK.PKr ilen).at? 0x200080000000 = some ⟨stub0, S3.blen ilen stub0⟩ := by
  have hb := S2BRanK.bytesK_le30 ilen fun o => (h o).2
  have hpl := S3.lower3_placed (bc := false) (C := S2BRanK.CKr ilen) (p := S2BRanK.PKr ilen) rfl rfl (fun o => (h o).1) (by omega)
  exact S3.codeAt_head hpl.1

/-- **The name writer without checks has the stub's first instruction at 0x200000000000.** -/
theorem PRu_at_base {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    (S2BRanH.PRu ilen).at? 0x200000000000 = some ⟨stub0, S3.blen ilen stub0⟩ := by
  have hb := S2BRanH.bytesU_le30 ilen fun o => (h o).2
  have hpl := S3.lower3_placed (bc := false) (C := S2BRanH.CRu ilen) (p := S2BRanH.PRu ilen) rfl rfl (fun o => (h o).1) (by omega)
  exact S3.codeAt_head hpl.1

/-- **The name writer with checks has the stub's first instruction at 0x200000000000.** -/
theorem PR_at_base {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    (S2BRanE.PR ilen).at? 0x200000000000 = some ⟨stub0, S3.blen ilen stub0⟩ := by
  have hb := S2BRanE.bytesR_le30 ilen fun o => (h o).2
  have hpl := S3.lower3_placed (bc := true) (C := S2BRanE.CR ilen) (p := S2BRanE.PR ilen) rfl rfl (fun o => (h o).1) (by omega)
  exact S3.codeAt_head hpl.1

/-- **One byte under its base the count has no instruction.** -/
theorem PKr_under_base {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) : (S2BRanK.PKr ilen).at? 0x20007FFFFFFF = none := by
  have e : (0x20007FFFFFFF : BitVec 64).toNat = 0x20007FFFFFFF := by decide
  cases hq : (S2BRanK.PKr ilen).at? 0x20007FFFFFFF with
  | none => rfl
  | some j => exact absurd (S2BRanK.PKr_range ilen h hq) (by omega)

/-- **One byte under its base the name writer without checks has no instruction.** -/
theorem PRu_under_base {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) : (S2BRanH.PRu ilen).at? 0x1FFFFFFFFFFF = none := by
  have e : (0x1FFFFFFFFFFF : BitVec 64).toNat = 0x1FFFFFFFFFFF := by decide
  cases hq : (S2BRanH.PRu ilen).at? 0x1FFFFFFFFFFF with
  | none => rfl
  | some j => exact absurd (S2BRanH.PRu_range ilen h hq) (by omega)

/-- **One byte under its base the name writer with checks has no instruction.** -/
theorem PR_under_base {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) : (S2BRanE.PR ilen).at? 0x1FFFFFFFFFFF = none := by
  have e : (0x1FFFFFFFFFFF : BitVec 64).toNat = 0x1FFFFFFFFFFF := by decide
  cases hq : (S2BRanE.PR ilen).at? 0x1FFFFFFFFFFF with
  | none => rfl
  | some j => exact absurd (S2BRanE.PR_range ilen h hq) (by omega)

/-- **`codes_apart` at the count's base: there the count has an instruction, and neither writer has one.** -/
theorem writers_none_at_count_base {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    (S2BRanH.PRu ilen).at? 0x200080000000 = none ∧ (S2BRanE.PR ilen).at? 0x200080000000 = none :=
  codes_apart (fun o => (h o).2) (PKr_at_base h)

/-- **At the writers' base, where each writer has an instruction, the count has none** (`codes_apart` read the other way). -/
theorem count_none_at_writers_base {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) : (S2BRanK.PKr ilen).at? 0x200000000000 = none := by
  cases hq : (S2BRanK.PKr ilen).at? 0x200000000000 with
  | none => rfl
  | some j =>
    have t := (codes_apart (fun o => (h o).2) hq).1
    rw [PRu_at_base h] at t
    cases t

/-! ## At s4/'s table of lengths -/

/-- s4/'s table gives the stub's first instruction 4 bytes. -/
theorem stub0_len : S3.blen S2BRan.S4.ilen stub0 = 4 := by decide +kernel

/-- **The count at s4/'s lengths has an instruction at 0x200080000000.** -/
theorem PKr_at_base_closed : (S2BRanK.PKr S2BRan.S4.ilen).at? 0x200080000000 = some ⟨stub0, 4⟩ := by
  have h := PKr_at_base S2BRan.S4.ilen_ok
  rw [stub0_len] at h
  exact h

/-- **The name writer without checks at s4/'s lengths has an instruction at 0x200000000000.** -/
theorem PRu_at_base_closed : (S2BRanH.PRu S2BRan.S4.ilen).at? 0x200000000000 = some ⟨stub0, 4⟩ := by
  have h := PRu_at_base S2BRan.S4.ilen_ok
  rw [stub0_len] at h
  exact h

/-- **The name writer with checks at s4/'s lengths has an instruction at 0x200000000000.** -/
theorem PR_at_base_closed : (S2BRanE.PR S2BRan.S4.ilen).at? 0x200000000000 = some ⟨stub0, 4⟩ := by
  have h := PR_at_base S2BRan.S4.ilen_ok
  rw [stub0_len] at h
  exact h

-- Each range theorem of TwoPassCode.lean at its program's own base: its premise is met.
example : 0x200080000000 ≤ (0x200080000000 : BitVec 64).toNat ∧ (0x200080000000 : BitVec 64).toNat ≤ 0x200080000000 + 2 ^ 30 :=
  S2BRanK.PKr_range S2BRan.S4.ilen (fun o => (S2BRan.S4.ilen_ok o).2) PKr_at_base_closed
example : 0x200000000000 ≤ (0x200000000000 : BitVec 64).toNat ∧ (0x200000000000 : BitVec 64).toNat ≤ 0x200000000000 + 2 ^ 30 :=
  S2BRanH.PRu_range S2BRan.S4.ilen (fun o => (S2BRan.S4.ilen_ok o).2) PRu_at_base_closed
example : 0x200000000000 ≤ (0x200000000000 : BitVec 64).toNat ∧ (0x200000000000 : BitVec 64).toNat ≤ 0x200000000000 + 2 ^ 30 :=
  S2BRanE.PR_range S2BRan.S4.ilen (fun o => (S2BRan.S4.ilen_ok o).2) PR_at_base_closed

end Brownfield.S2BTwo

#print axioms Brownfield.S2BTwo.PKr_at_base
#print axioms Brownfield.S2BTwo.PRu_at_base
#print axioms Brownfield.S2BTwo.PR_at_base
#print axioms Brownfield.S2BTwo.PKr_under_base
#print axioms Brownfield.S2BTwo.PRu_under_base
#print axioms Brownfield.S2BTwo.PR_under_base
#print axioms Brownfield.S2BTwo.writers_none_at_count_base
#print axioms Brownfield.S2BTwo.count_none_at_writers_base
#print axioms Brownfield.S2BTwo.stub0_len
#print axioms Brownfield.S2BTwo.PKr_at_base_closed
#print axioms Brownfield.S2BTwo.PRu_at_base_closed
#print axioms Brownfield.S2BTwo.PR_at_base_closed
