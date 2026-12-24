/-
  REDS of row 1140 (PREDICTIONS-CARES-CODE-AT).
  R1: the count has the stub's first instruction ONE BYTE UNDER its base. From the closed line the only way there is the equation of the two addresses.
  R2: the count has NO instruction AT its base; the proof is `PKr_under_base`'s with the address changed.
-/
import Brownfield.S2B.TwoPassCodeAt

namespace Brownfield.S2BTwo

namespace R1
-- The MUTANT: an instruction of the count at 0x20007FFFFFFF.
example : (S2BRanK.PKr S2BRan.S4.ilen).at? 0x20007FFFFFFF = some ⟨stub0, 4⟩ := by
  have e : (0x20007FFFFFFF : BitVec 64) = 0x200080000000 := by decide
  rw [e]
  exact PKr_at_base_closed
end R1

namespace R2
-- The MUTANT: no instruction of the count at 0x200080000000.
example {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) : (S2BRanK.PKr ilen).at? 0x200080000000 = none := by
  have e : (0x200080000000 : BitVec 64).toNat = 0x200080000000 := by decide
  cases hq : (S2BRanK.PKr ilen).at? 0x200080000000 with
  | none => rfl
  | some j => exact absurd (S2BRanK.PKr_range ilen h hq) (by omega)
end R2

end Brownfield.S2BTwo
