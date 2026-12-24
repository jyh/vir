/-
  RED of row 1144 (PREDICTIONS-CARES-IMAGE-ONLY).
  R1: an instruction of a program of two lists is the FIRST list's (the second list dropped from `two_only`); the proof is the module's with `Or.inl` and `Or.inr` taken out.
-/
import Brownfield.S2B.TwoPassImageOnly

namespace Brownfield.S2BImg

namespace R1
-- The MUTANT: an instruction of a program of two lists is the first list's.
example {l₁ l₂ : List (BitVec 64 × X86.Instr)} {a : BitVec 64} {i : X86.Instr} (hi : ({ code := l₁ ++ l₂ } : X86.Program).at? a = some i) :
    ({ code := l₁ } : X86.Program).at? a = some i := by
  rw [at?_app_or] at hi
  cases hk : ({ code := l₁ } : X86.Program).at? a with
  | some j => rw [hk] at hi; exact hi
  | none => rw [hk] at hi; exact hi
end R1

end Brownfield.S2BImg
