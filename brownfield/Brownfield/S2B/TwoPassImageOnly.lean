/-
  Row 1144 (PREDICTIONS-CARES-IMAGE-ONLY): AN IMAGE OF TwoPassImage.lean HOLDS NOTHING BUT ITS TWO CODES.
  TwoPassImage.lean's containments go one way: every instruction of the count, and of a writer, is one of the image at the same address. Here the other way:
  - `at?_app_or`, `two_only`: a program whose code list is two lists answers at an address as the first list where that has an instruction, and as the second where the first has none.
  - `imgU_only`, `imgC_only` (NO premise): an instruction of the image at an address is the count's or the writer's at that address.
  - `imgU_one`, `imgC_one` (for a table with lengths of at most 15): exactly one of the two has it; the other has NO instruction at that address (`codes_apart`, row 1138).
  - Four `example`s: `imgU_one` and `imgC_one` at each base, at s4/'s table.
  What it does NOT say: anything of a run; which of the two an address belongs to, for an address that is not written here; anything of bytes; one program with all three codes;
  that the list of an image has no pair twice (an answer is the FIRST pair at an address; this file is about answers, not about the list).
-/
import Brownfield.S2B.TwoPassImage

namespace Brownfield.S2BImg
open Brownfield.S2BRanH (PRu)
open Brownfield.S2BRanK (PKr)

/-- A program of two lists answers as the first list's program where that has an instruction, else as the second's. -/
theorem at?_app_or (l₁ l₂ : List (BitVec 64 × X86.Instr)) (a : BitVec 64) :
    ({ code := l₁ ++ l₂ } : X86.Program).at? a = (({ code := l₁ } : X86.Program).at? a).or (({ code := l₂ } : X86.Program).at? a) := by
  simp only [X86.Program.at?, List.find?_append]
  cases h : List.find? (fun q : BitVec 64 × X86.Instr => q.1 == a) l₁ <;> simp [h]

/-- **An instruction of a program of two lists is the first list's or the second's, at the same address.** -/
theorem two_only {l₁ l₂ : List (BitVec 64 × X86.Instr)} {a : BitVec 64} {i : X86.Instr} (hi : ({ code := l₁ ++ l₂ } : X86.Program).at? a = some i) :
    ({ code := l₁ } : X86.Program).at? a = some i ∨ ({ code := l₂ } : X86.Program).at? a = some i := by
  rw [at?_app_or] at hi
  cases hk : ({ code := l₁ } : X86.Program).at? a with
  | some j => rw [hk] at hi; exact Or.inl hi
  | none => rw [hk] at hi; exact Or.inr hi

/-- **An instruction of the image without checks is the count's or the name writer's without checks, at the same address.** No premise. -/
theorem imgU_only {ilen : X86.Op → Nat} {a : BitVec 64} {i : X86.Instr} (hi : (imgU ilen).at? a = some i) :
    (PKr ilen).at? a = some i ∨ (PRu ilen).at? a = some i :=
  two_only (l₁ := (PKr ilen).code) (l₂ := (PRu ilen).code) hi

/-- **An instruction of the image with checks is the count's or the name writer's with checks, at the same address.** No premise. -/
theorem imgC_only {ilen : X86.Op → Nat} {a : BitVec 64} {i : X86.Instr} (hi : (imgC ilen).at? a = some i) :
    (PKr ilen).at? a = some i ∨ (S2BRanE.PR ilen).at? a = some i :=
  two_only (l₁ := (PKr ilen).code) (l₂ := (S2BRanE.PR ilen).code) hi

/-- **Exactly one: an instruction of the image without checks is the count's and the writer has none there, or it is the writer's and the count has none there.** -/
theorem imgU_one {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) {a : BitVec 64} {i : X86.Instr} (hi : (imgU ilen).at? a = some i) :
    ((PKr ilen).at? a = some i ∧ (PRu ilen).at? a = none) ∨ ((PKr ilen).at? a = none ∧ (PRu ilen).at? a = some i) := by
  rcases imgU_only hi with hk | hw
  · exact Or.inl ⟨hk, (S2BTwo.codes_apart h hk).1⟩
  · refine Or.inr ⟨?_, hw⟩
    cases hk : (PKr ilen).at? a with
    | none => rfl
    | some j =>
      have t := (S2BTwo.codes_apart h hk).1
      rw [hw] at t
      cases t

/-- **Exactly one, for the image with checks.** -/
theorem imgC_one {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) {a : BitVec 64} {i : X86.Instr} (hi : (imgC ilen).at? a = some i) :
    ((PKr ilen).at? a = some i ∧ (S2BRanE.PR ilen).at? a = none) ∨ ((PKr ilen).at? a = none ∧ (S2BRanE.PR ilen).at? a = some i) := by
  rcases imgC_only hi with hk | hw
  · exact Or.inl ⟨hk, (S2BTwo.codes_apart h hk).2⟩
  · refine Or.inr ⟨?_, hw⟩
    cases hk : (PKr ilen).at? a with
    | none => rfl
    | some j =>
      have t := (S2BTwo.codes_apart h hk).2
      rw [hw] at t
      cases t

-- At s4/'s table: `imgU_one` and `imgC_one` at each base, where `imgU_at` and `imgC_at` give the image an instruction. Its premise is met.
example := imgU_one (fun o => (S2BRan.S4.ilen_ok o).2) (imgU_at S2BRan.S4.ilen_ok).1
example := imgU_one (fun o => (S2BRan.S4.ilen_ok o).2) (imgU_at S2BRan.S4.ilen_ok).2
example := imgC_one (fun o => (S2BRan.S4.ilen_ok o).2) (imgC_at S2BRan.S4.ilen_ok).1
example := imgC_one (fun o => (S2BRan.S4.ilen_ok o).2) (imgC_at S2BRan.S4.ilen_ok).2

end Brownfield.S2BImg

#print axioms Brownfield.S2BImg.at?_app_or
#print axioms Brownfield.S2BImg.two_only
#print axioms Brownfield.S2BImg.imgU_only
#print axioms Brownfield.S2BImg.imgC_only
#print axioms Brownfield.S2BImg.imgU_one
#print axioms Brownfield.S2BImg.imgC_one
