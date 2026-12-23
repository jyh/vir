/-
  STATUS-vir row 530, PROBE bf-099 (not a result): bf-098's kernel rejected `toNat_dec64`/`toNat_dec32` (deep recursion), while
  `toNat_sub64` passed. Four candidate proofs of the 64-bit decrement, side by side; the build reports which ones the kernel accepts.
-/
import Mathlib

namespace DecProbe

/-- (A) generic in the width, no literal; the 64-bit form by a bridge. -/
theorem decA {w : Nat} (x : BitVec w) (h : 1 ≤ x.toNat) : (x + BitVec.allOnes w).toNat = x.toNat - 1 := by
  have hx := x.isLt
  have hN : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [BitVec.toNat_add, BitVec.toNat_allOnes,
    show x.toNat + (2 ^ w - 1) = (x.toNat - 1) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bridge64 : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := by decide

theorem decA64 (x : BitVec 64) (h : 1 ≤ x.toNat) : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
  rw [bridge64]; exact decA x h

/-- (B) bv_omega alone. -/
theorem decB (x : BitVec 64) (h : 1 ≤ x.toNat) : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
  bv_omega

/-- (C) toNat_add and toNat_ofNat only (no reduce simprocs), then omega. -/
theorem decC (x : BitVec 64) (h : 1 ≤ x.toNat) : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
  have hx := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- (D) the 32-bit form through (A). -/
theorem bridge32 : (4294967295#32 : BitVec 32) = BitVec.allOnes 32 := by decide

theorem decA32 (x : BitVec 32) (h : 1 ≤ x.toNat) : (x + 4294967295#32).toNat = x.toNat - 1 := by
  rw [bridge32]; exact decA x h

end DecProbe

#print axioms DecProbe.decA64
#print axioms DecProbe.decA32
#print axioms DecProbe.decB
#print axioms DecProbe.decC
