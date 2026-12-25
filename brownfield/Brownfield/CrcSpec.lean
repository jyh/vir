/-
  STATUS-vir row 556 (PREDICTIONS-CRC32-VALUE CV2-CV4): the CRC-32 SPEC, bit by bit, from zlib's C and the CRC catalogue
  (CRC-32/ISO-HDLC: reflected, polynomial 0xedb88320, pre- and post-conditioned by 0xffffffff), at the C's 64-bit uLong. It is not
  read from T's term. Then the two facts that tie it to a table-driven loop:
  - the ROUND lemma (CV4): `(c >>> 8) ^^^ crc8 ((c ^^^ d) &&& 0xff) = crc8 (c ^^^ d)` for d < 256, from crcBit's XOR-linearity
    (no bv_decide);
  - the TABLE lemma (CV3): zlib's generated table, entry j read as T reads a table cell, is `crc8 j`, for all 256 j, by ONE
    kernel decide.
-/
import Brownfield.Crc32Table

namespace Brownfield.CRS

/-- The reflected polynomial. -/
def poly : BitVec 64 := 0xedb88320#64

/-- The polynomial when the low bit was set, else 0. -/
def msk (b : Bool) : BitVec 64 := if b then poly else 0#64

/-- One reflected CRC-32 step: shift right, XOR the polynomial when the low bit was set. -/
def crcBit (c : BitVec 64) : BitVec 64 := (c >>> 1) ^^^ msk (c.getLsbD 0)

/-- Eight steps: one byte's worth. -/
def crc8 (c : BitVec 64) : BitVec 64 := crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit c)))))))

/-- A cell's low byte as a `const unsigned char` load reads it, zero-extended to 64 bits. -/
def byteB (x : Int) : BitVec 64 := BitVec.setWidth 64 (BitVec.ofInt 8 x)

/-- The running register over the n cells from p, one byte at a time. -/
def crcRun (c : BitVec 64) (f : Int → Int) (p : Int) : Nat → BitVec 64
  | 0 => c
  | n + 1 => crc8 (crcRun c f p n ^^^ byteB (f (p + n)))

/-- CRC-32 of the n cells from p, continuing from crc (the C's `(~crc) & 0xffffffff` in, `^ 0xffffffff` out). -/
def crc32Val (crc : Int) (f : Int → Int) (p : Int) (n : Nat) : BitVec 64 :=
  crcRun (~~~(BitVec.ofInt 64 crc) &&& 0xffffffff#64) f p n ^^^ 0xffffffff#64

/-- CV2 (i): the catalogue's check value, over the cells "123456789" (cell i holds '1' + i). -/
example : crc32Val 0 (fun i => 49 + i) 0 9 = 0xcbf43926#64 := by decide +kernel
/-- CV2 (ii): one cell 0 (the value the zero-table red contrasts with). -/
example : crc32Val 0 (fun _ => 0) 0 1 = 0xd202ef8d#64 := by decide +kernel

/-! ## CV4: XOR-linearity and the round -/

theorem msk_xor (x y : Bool) : msk (x ^^ y) = msk x ^^^ msk y := by
  cases x <;> cases y <;> simp [msk]

theorem crcBit_xor (a b : BitVec 64) : crcBit (a ^^^ b) = crcBit a ^^^ crcBit b := by
  simp only [crcBit, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib, msk_xor]
  ac_rfl

theorem crc8_xor (a b : BitVec 64) : crc8 (a ^^^ b) = crc8 a ^^^ crc8 b := by
  simp only [crc8, crcBit_xor]

theorem crcBit_even (y : BitVec 64) (h : y.getLsbD 0 = false) : crcBit y = y >>> 1 := by
  rw [crcBit, h]
  exact BitVec.xor_zero

/-- The high part `x >>> 8 <<< 8` has its low 8 bits clear, so each of crc8's steps on it is a plain shift. -/
theorem hi_step (x : BitVec 64) (k : Nat) (hk : k < 8) :
    crcBit (x >>> 8 <<< 8 >>> k) = x >>> 8 <<< 8 >>> (k + 1) := by
  have h0 : (x >>> 8 <<< 8 >>> k).getLsbD 0 = false := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    simp [hk]
  rw [crcBit_even _ h0, BitVec.shiftRight_add (x >>> 8 <<< 8) k 1]

theorem hi_back (x : BitVec 64) : x >>> 8 <<< 8 >>> 8 = x >>> 8 := by
  apply BitVec.eq_of_toNat_eq
  show (x >>> 8 <<< 8).toNat >>> 8 = x.toNat >>> 8
  rw [BitVec.toNat_shiftLeft]
  show (x.toNat >>> 8 <<< 8 % 2 ^ 64) >>> 8 = x.toNat >>> 8
  rw [Nat.shiftLeft_eq]
  repeat rw [Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem crc8_hi (x : BitVec 64) : crc8 (x >>> 8 <<< 8) = x >>> 8 := by
  have e0 : crcBit (x >>> 8 <<< 8) = x >>> 8 <<< 8 >>> 1 := by
    apply crcBit_even
    rw [BitVec.getLsbD_shiftLeft]
    simp
  have e1 : crcBit (x >>> 8 <<< 8 >>> 1) = x >>> 8 <<< 8 >>> 2 := hi_step x 1 (by decide)
  have e2 : crcBit (x >>> 8 <<< 8 >>> 2) = x >>> 8 <<< 8 >>> 3 := hi_step x 2 (by decide)
  have e3 : crcBit (x >>> 8 <<< 8 >>> 3) = x >>> 8 <<< 8 >>> 4 := hi_step x 3 (by decide)
  have e4 : crcBit (x >>> 8 <<< 8 >>> 4) = x >>> 8 <<< 8 >>> 5 := hi_step x 4 (by decide)
  have e5 : crcBit (x >>> 8 <<< 8 >>> 5) = x >>> 8 <<< 8 >>> 6 := hi_step x 5 (by decide)
  have e6 : crcBit (x >>> 8 <<< 8 >>> 6) = x >>> 8 <<< 8 >>> 7 := hi_step x 6 (by decide)
  have e7 : crcBit (x >>> 8 <<< 8 >>> 7) = x >>> 8 <<< 8 >>> 8 := hi_step x 7 (by decide)
  unfold crc8
  rw [e0, e1, e2, e3, e4, e5, e6, e7, hi_back]

/-- 0xff's bit i is set exactly below 8. -/
theorem m255 (i : Nat) : (255#64).getLsbD i = decide (i < 8) :=
  Nat.testBit_two_pow_sub_one 8 i

theorem split8 (x : BitVec 64) : x = (x >>> 8 <<< 8) ^^^ (x &&& 255#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, m255]
  by_cases h8 : i < 8
  · simp [h8]
  · have e : 8 + (i - 8) = i := by omega
    simp [h8, hi, e]

theorem crc8_split (x : BitVec 64) : crc8 x = (x >>> 8) ^^^ crc8 (x &&& 255#64) :=
  calc crc8 x = crc8 ((x >>> 8 <<< 8) ^^^ (x &&& 255#64)) := congrArg crc8 (split8 x)
    _ = crc8 (x >>> 8 <<< 8) ^^^ crc8 (x &&& 255#64) := crc8_xor _ _
    _ = (x >>> 8) ^^^ crc8 (x &&& 255#64) := by rw [crc8_hi]

/-- CV4: one table-driven round is one spec byte step, for every 64-bit register c and every byte d. -/
theorem round (c d : BitVec 64) (hd : d.toNat < 256) : (c >>> 8) ^^^ crc8 ((c ^^^ d) &&& 255#64) = crc8 (c ^^^ d) := by
  have hd8 : d >>> 8 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    show d.toNat >>> 8 = 0
    rw [Nat.shiftRight_eq_div_pow]
    show d.toNat / 256 = 0
    omega
  rw [crc8_split (c ^^^ d), BitVec.ushiftRight_xor_distrib, hd8, BitVec.xor_zero]

/-! ## CV3: zlib's table, entry by entry -/

/-- Table entry j as T reads a table cell: the cell's Int as an i32, zero-extended to 64. -/
def tabEntry (j : Nat) : BitVec 64 := BitVec.setWidth 64 (BitVec.ofInt 32 ((zTab.getD j 0 : Nat) : Int))

/-- CV3: all 256 entries of the generated table are crc8 of their index, by ONE kernel decide. -/
theorem table_ok : ∀ j : Fin 256, tabEntry j.val = crc8 (BitVec.ofNat 64 j.val) := by decide +kernel

/-- The table read at a masked index. -/
theorem tab_read (x : BitVec 64) (hx : x.toNat < 256) : tabEntry x.toNat = crc8 x := by
  have h : tabEntry x.toNat = crc8 (BitVec.ofNat 64 x.toNat) := table_ok ⟨x.toNat, hx⟩
  rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Brownfield.CRS

#print axioms Brownfield.CRS.crcBit_xor
#print axioms Brownfield.CRS.crc8_split
#print axioms Brownfield.CRS.round
#print axioms Brownfield.CRS.table_ok
#print axioms Brownfield.CRS.tab_read
