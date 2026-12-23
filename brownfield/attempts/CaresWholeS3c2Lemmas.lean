/-
  STATUS-vir row 792 S3c-2 LEMMA PROBE (exploratory, before any pin): the tools S3c-2's exact heaps need, each tried once.
  (1) put_set_q: a store into a cell P already holds; (2) put_get_q: a read of one; (3) the two QID bytes in the stepper's
  forms read in probe 4 (bf-719): setWidth 8 (and (sshiftRight (setWidth 32 id) 8) 255) and setWidth 8 (and (setWidth 32 id) 255).
-/
import Brownfield.GreenCaresWholeJS3c1

namespace Brownfield.WJL
open VIRC VIRL1 VIRL2
open Brownfield.SU (put)

theorem put_set_q (ua : Int) (P : List Nat) (g : Int → Int) (q k : Int) (n : Nat) (h0 : 0 ≤ q + k)
    (hl : q + k < P.length) :
    Function.update (put ua P g) (ua + (q + k)) (n : Int) = put ua (P.set (q + k).toNat n) g := by
  funext a
  by_cases ha : a = ua + (q + k)
  · subst ha
    rw [Function.update_self]
    simp only [put, List.length_set]
    rw [if_pos (by omega)]
    have hk : (ua + (q + k) - ua).toNat = (q + k).toNat := by omega
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    simp
  · rw [Function.update_of_ne ha]
    simp only [put, List.length_set]
    by_cases h1 : ua ≤ a ∧ a < ua + P.length
    · rw [if_pos h1, if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (by omega)]
    · rw [if_neg h1, if_neg h1]

theorem put_get_q (ua : Int) (P : List Nat) (g : Int → Int) (q k : Int) (h0 : 0 ≤ q + k) (hl : q + k < P.length) :
    put ua P g (ua + (q + k)) = ((P.getD (q + k).toNat 0 : Nat) : Int) := by
  simp only [put]
  rw [if_pos (by omega)]
  have hk : (ua + (q + k) - ua).toNat = (q + k).toNat := by omega
  rw [hk]

theorem qid_lo (x : BitVec 16) :
    (BitVec.setWidth WPair.p8_32.lo.n (Bin.and.ap (BitVec.setWidth WPair.p16_32.hi.n x) 255#Width.w32.n)).toNat
      = x.toNat % 256 := by
  show (BitVec.setWidth 8 ((BitVec.setWidth 32 x) &&& 255#32)).toNat = x.toNat % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h255]
  have hx := x.isLt
  omega

theorem qid_hi (x : BitVec 16) :
    (BitVec.setWidth WPair.p8_32.lo.n
      (Bin.and.ap ((BitVec.setWidth WPair.p16_32.hi.n x).sshiftRight (8#Width.w32.n).toNat) 255#Width.w32.n)).toNat
      = x.toNat / 256 % 256 := by
  show (BitVec.setWidth 8 (((BitVec.setWidth 32 x).sshiftRight 8) &&& 255#32)).toNat = x.toNat / 256 % 256
  have hm : (BitVec.setWidth 32 x).msb = false := by
    simp [BitVec.msb_setWidth]
  rw [BitVec.sshiftRight_eq_of_msb_false hm]
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  omega

end Brownfield.WJL

#print axioms Brownfield.WJL.put_set_q
#print axioms Brownfield.WJL.put_get_q
#print axioms Brownfield.WJL.qid_lo
#print axioms Brownfield.WJL.qid_hi
