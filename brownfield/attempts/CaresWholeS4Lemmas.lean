/-
  STATUS-vir row 792 S4 LEMMA PROBE 13 (exploratory, before any pin): the tools the exact tail needs, each tried once.
  (1) rdCap0 / rdCap11: block 52's 255-byte test in the stepper's form (probe 12, bf-754), read back as `decide (271 < q)`
      (max_udp_size = 0) or `decide (282 < q)` (≠ 0), for 0 ≤ q < 2^63;
  (2) bl32: block 54's stored length, `toIntU 32 (trunc 32 buflen)` with buflen = `ofInt 64 (q - 0)`, reads back as q.
-/
import Brownfield.GreenCaresWholeJS3c2d

namespace Brownfield.WJL13
open VIRC VIRL1 VIRL2

theorem rdCap0 (q : Int) (hq0 : 0 ≤ q) (hq : q < 9223372036854775808) :
    Cmp.ult.ap (BitVec.signExtend WPair.p32_64.hi.n (271#Width.w32.n + 0#Width.w32.n)) (BitVec.ofInt Width.w64.n (q - 0))
      = decide (271 < q) := by
  show BitVec.ult (BitVec.signExtend 64 (271#32 + 0#32)) (BitVec.ofInt 64 (q - 0)) = decide (271 < q)
  have h1 : BitVec.signExtend 64 (271#32 + 0#32) = 271#64 := by decide
  rw [h1]
  simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Int.sub_zero]
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

theorem rdCap11 (q : Int) (hq0 : 0 ≤ q) (hq : q < 9223372036854775808) :
    Cmp.ult.ap (BitVec.signExtend WPair.p32_64.hi.n (271#Width.w32.n + 11#Width.w32.n)) (BitVec.ofInt Width.w64.n (q - 0))
      = decide (282 < q) := by
  show BitVec.ult (BitVec.signExtend 64 (271#32 + 11#32)) (BitVec.ofInt 64 (q - 0)) = decide (282 < q)
  have h1 : BitVec.signExtend 64 (271#32 + 11#32) = 282#64 := by decide
  rw [h1]
  simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Int.sub_zero]
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

theorem bl32 (q : Int) (hq0 : 0 ≤ q) (hq : q < 4294967296) :
    (((BitVec.setWidth WPair.p32_64.lo.n (BitVec.ofInt Width.w64.n (q - 0))).toNat : Nat) : Int) = q := by
  show (((BitVec.setWidth 32 (BitVec.ofInt 64 (q - 0))).toNat : Nat) : Int) = q
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, Int.sub_zero]
  omega

end Brownfield.WJL13

#print axioms Brownfield.WJL13.rdCap0
#print axioms Brownfield.WJL13.rdCap11
#print axioms Brownfield.WJL13.bl32
