/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 3): reading the wrapper's memory by address arithmetic. GENERIC.
  - `apart_toNat`: two 8-byte spans whose addresses are 8 apart, with no wrap, are `Apart`;
  - `putN_far`: a read 8 bytes wide outside a `putN` block sees the memory under it; `putN_at`: inside, at slot j, it sees word j;
  - `read_putN_far`: the same for one byte; `ofInt_byte`: a byte's value as an Int, made a word again, is the byte zero-extended.
-/
import Brownfield.WrapLoop

namespace Brownfield.WM
open VIRC X86 S3 Brownfield.BH

theorem apart_toNat {a b : W} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    VIRBridge.Apart a b := by
  intro i j hi hj e
  have := congrArg BitVec.toNat e
  rw [add_toNat (by omega), add_toNat (by omega)] at this
  omega

/-- A read outside a `putN` block. -/
theorem putN_far (f : Nat → W) (a : W) (m : Mem) (n : Nat) (b : W) (ha : a.toNat + 8 * n ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 * n ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : (putN f a m n).readN b 8 = m.readN b 8 :=
  putN_over f a m b n fun j hj => apart_toNat (by rw [add_toNat (by omega)]; omega) hb (by rw [add_toNat (by omega)]; omega)

/-- A read inside a `putN` block, at slot j. -/
theorem putN_at (f : Nat → W) (a : W) (m : Mem) (n j : Nat) (hj : j < n) (ha : a.toNat + 8 * n ≤ 2 ^ 64) :
    (putN f a m n).readN (a + BitVec.ofNat 64 (8 * j)) 8 = f j :=
  putN_read f a m n j hj fun k l hk hl hkl =>
    apart_toNat (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega), add_toNat (by omega)]; omega)

/-- One byte outside a `putN` block. -/
theorem read_putN_far (f : Nat → W) (a : W) (m : Mem) (n : Nat) (b : W) (ha : a.toNat + 8 * n ≤ 2 ^ 64)
    (h : a.toNat + 8 * n ≤ b.toNat ∨ b.toNat < a.toNat) : (putN f a m n).read b = m.read b :=
  Brownfield.WR.putN_read_byte f a m b n fun k hk i hi e => by
    have := congrArg BitVec.toNat e
    rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at this
    omega

theorem ofInt_byte (x : BitVec 8) : BitVec.ofInt 64 (x.toNat : Int) = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have := x.isLt
  have h1 : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  omega

end Brownfield.WM

#print axioms Brownfield.WM.apart_toNat
#print axioms Brownfield.WM.putN_far
#print axioms Brownfield.WM.putN_at
#print axioms Brownfield.WM.read_putN_far
#print axioms Brownfield.WM.ofInt_byte
