/-
  STATUS-vir row 792 S3c-2d LEMMA PROBE (exploratory, before any pin): the tools blocks 46 and 51 need, each tried once.
  (1) tc_lo / tc_hi: a 16-bit field's bytes from a 32-bit int (type, class, max_udp_size), in the stepper's form, the high
      byte's `sshiftRight` with the msb SET or clear (qid_hi assumed it clear);
  (2) put_app_j: a store just past P appends to it (b46 writes the root 0, type and class beyond the label output).
-/
import Brownfield.GreenCaresWholeJS3c2a

namespace Brownfield.WJL2
open VIRC VIRL1 VIRL2
open Brownfield.SU (put put_snoc)

theorem tc_lo (x : BitVec 32) :
    (BitVec.setWidth WPair.p8_32.lo.n (Bin.and.ap x 255#Width.w32.n)).toNat = x.toNat % 256 := by
  show (BitVec.setWidth 8 (x &&& 255#32)).toNat = x.toNat % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h255]
  omega

theorem tc_hi (x : BitVec 32) :
    (BitVec.setWidth WPair.p8_32.lo.n
      (Bin.and.ap (x.sshiftRight (8#Width.w32.n).toNat) 255#Width.w32.n)).toNat = x.toNat / 256 % 256 := by
  show (BitVec.setWidth 8 ((x.sshiftRight 8) &&& 255#32)).toNat = x.toNat / 256 % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  have hx := x.isLt
  cases hm : x.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false hm]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.sshiftRight_eq_of_msb_true hm]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
    omega

theorem put_app_j (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (n : Nat) (hj : j = P.length) :
    Function.update (put ua P g) (ua + j) (n : Int) = put ua (P ++ [n]) g := by
  rw [put_snoc ua P g n (t := j) hj.symm]

end Brownfield.WJL2

#print axioms Brownfield.WJL2.tc_lo
#print axioms Brownfield.WJL2.tc_hi
#print axioms Brownfield.WJL2.put_app_j
