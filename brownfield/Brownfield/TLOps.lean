/-
  STATUS-vir row 513 (PREDICTIONS-TL-GREEN): the bricks of BF5 over T's LAYER term. Each is `MOp.apply` of one operator that
  TL_sum_copy's loop uses, on `ofInt` values inside the operator's range, stated in the form `mop_at` takes. Core lemmas only
  (`BitVec.toInt_ofInt`, `Int.bmod_eq_of_le`, `BitVec.toInt_signExtend`, `BitVec.toNat_ofInt`); no `bv_decide`, no Mathlib.
  The operators are read from TL_sum_copy.lean: cmp slt 32, chk addNsw 32, sext 32→64, toIntS 64, ofInt 8/32, zext 8→32, toIntU 8.
-/
import VIRL2.Axioms

namespace Brownfield
open VIRL1 VIRL2

theorem constsOf_one (c : Const) : VIRL1.constsOf [(Atom.const c : Atom₂)] = some [c] := rfl
theorem constsOf_two (c₁ c₂ : Const) : VIRL1.constsOf [(Atom.const c₁ : Atom₂), Atom.const c₂] = some [c₁, c₂] := rfl

/-- `ofInt 32` is faithful on the i32 range. -/
theorem toInt32 {a : Int} (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) : (BitVec.ofInt 32 a).toInt = a := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `ofInt 64` is faithful on the i64 range. -/
theorem toInt64 {a : Int} (h1 : -9223372036854775808 ≤ a) (h2 : a < 9223372036854775808) :
    (BitVec.ofInt 64 a).toInt = a := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `ofInt 8` on a cell value 0..255 reads back as that value, unsigned. -/
theorem toNat8 {c : Int} (h1 : 0 ≤ c) (h2 : c ≤ 255) : (BitVec.ofInt 8 c).toNat = c.toNat := by
  rw [BitVec.toNat_ofInt]; congr 1; exact Int.emod_eq_of_lt h1 (by omega)

/-- `icmp slt i32`: `cmp slt 32` answers `a < b` on the i32 range. -/
theorem cmp_slt32 {a b : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b) (hb2 : b < 2147483648) :
    (MOp.cmp .slt .w32).apply [.bits .w32 (BitVec.ofInt 32 a), .bits .w32 (BitVec.ofInt 32 b)] = some (.bool (decide (a < b))) := by
  have h := @BitVec.slt_iff_toInt_lt 32 (BitVec.ofInt 32 a) (BitVec.ofInt 32 b)
  rw [toInt32 ha1 ha2, toInt32 hb1 hb2] at h
  show some (Const.bool ((BitVec.ofInt 32 a).slt (BitVec.ofInt 32 b))) = _
  congr 2
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact h

/-- `add nsw i32`: `chk addNsw 32` answers the sum when it fits (no fault). -/
theorem addNsw32 {a b : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b) (hb2 : b < 2147483648)
    (hs1 : -2147483648 ≤ a + b) (hs2 : a + b < 2147483648) :
    (MOp.chk .addNsw .w32).apply [.bits .w32 (BitVec.ofInt 32 a), .bits .w32 (BitVec.ofInt 32 b)]
      = some (.bits .w32 (BitVec.ofInt 32 (a + b))) := by
  have hf : VIRL2.fitsS 32 ((BitVec.ofInt 32 a).toInt + (BitVec.ofInt 32 b).toInt) = true := by
    rw [toInt32 ha1 ha2, toInt32 hb1 hb2]; simp only [VIRL2.fitsS, decide_eq_true_eq]; omega
  show (if VIRL2.fitsS 32 ((BitVec.ofInt 32 a).toInt + (BitVec.ofInt 32 b).toInt) = true
      then some (BitVec.ofInt 32 a + BitVec.ofInt 32 b) else none).bind (fun r => some (Const.bits .w32 r)) = _
  rw [if_pos hf, BitVec.ofInt_add]
  rfl

/-- `sext i32 to i64`: on the i32 range, the 64-bit value reads as the same integer. -/
theorem sext32_64 {a : Int} (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) :
    (MOp.sext .p32_64).apply [.bits .w32 (BitVec.ofInt 32 a)] = some (.bits .w64 (BitVec.ofInt 64 a)) := by
  have he : (BitVec.ofInt 32 a).signExtend 64 = BitVec.ofInt 64 a := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, toInt32 h1 h2, toInt64 (by omega) (by omega), show min 64 32 = 32 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  show some (Const.bits .w64 ((BitVec.ofInt 32 a).signExtend 64)) = _
  rw [he]

/-- `toInt_s 64` of an i64-range value is that integer. -/
theorem toIntS64 {a : Int} (h1 : -9223372036854775808 ≤ a) (h2 : a < 9223372036854775808) :
    (MOp.toIntS .w64).apply [.bits .w64 (BitVec.ofInt 64 a)] = some (.int a) := by
  show some (Const.int (BitVec.ofInt 64 a).toInt) = _
  rw [toInt64 h1 h2]

/-- `ofInt N` of an integer constant: the definition. -/
theorem ofIntW (w : Width) (z : Int) : (MOp.ofInt w).apply [.int z] = some (.bits w (BitVec.ofInt w.n z)) := rfl

/-- `zext i8 to i32` on a cell value 0..255. -/
theorem zext8_32 {c : Int} (h1 : 0 ≤ c) (h2 : c ≤ 255) :
    (MOp.zext .p8_32).apply [.bits .w8 (BitVec.ofInt 8 c)] = some (.bits .w32 (BitVec.ofInt 32 c)) := by
  have he : (BitVec.ofInt 8 c).setWidth 32 = BitVec.ofInt 32 c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat8 h1 h2, BitVec.toNat_ofInt]
    have : c % ((2 ^ 32 : Nat) : Int) = c := Int.emod_eq_of_lt h1 (by omega)
    rw [this]; omega
  show some (Const.bits .w32 ((BitVec.ofInt 8 c).setWidth 32)) = _
  rw [he]

/-- `toInt_u 8` on a cell value 0..255 is that value: the store writes it back unchanged. -/
theorem toIntU8 {c : Int} (h1 : 0 ≤ c) (h2 : c ≤ 255) :
    (MOp.toIntU .w8).apply [.bits .w8 (BitVec.ofInt 8 c)] = some (.int c) := by
  show some (Const.int ((BitVec.ofInt 8 c).toNat : Int)) = _
  rw [toNat8 h1 h2]; congr 2; omega

end Brownfield

#print axioms Brownfield.cmp_slt32
#print axioms Brownfield.addNsw32
#print axioms Brownfield.sext32_64
#print axioms Brownfield.toIntS64
#print axioms Brownfield.zext8_32
#print axioms Brownfield.toIntU8
