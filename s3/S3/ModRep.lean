/-
  O95, the fixed-width layer at S3 (DECLARATIONS-S3 Addendum 17): the REPRESENTATION lemmas for the `bin` and `un` classes, each
  GENERIC in the width n ≤ 64, never per width. A `bits n` value is held ZERO-EXTENDED in one 64-bit word (`rep`, S2's `encW`).
  `zxW n` is what Addendum 17's `zx` leaves in rdx: the and-mask with 2ⁿ − 1, and nothing at 64. Each lemma says that the 64-bit
  operation S3 emits, followed by `zx`, computes the representation of the source operation.
  Lean core only. No `bv_decide`: its SAT path rests on a native axiom (the spike's finding, row 499).
-/
import S3.Lower3

namespace S3
open VIRC

/-- A width-n value in one word, zero-extended. -/
def rep {n : Nat} (a : BitVec n) : W := a.setWidth 64

/-- `zx`'s effect on rdx: the low n bits by the and-mask for n < 64, the word itself at 64. -/
def zxW (n : Nat) (x : W) : W := if n < 64 then x &&& BitVec.ofNat 64 (2 ^ n - 1) else x

theorem pow_le64 {n : Nat} (h : n ≤ 64) : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h

theorem rep_toNat {n : Nat} (h : n ≤ 64) (a : BitVec n) : (rep a).toNat = a.toNat := by
  have := a.isLt; have := pow_le64 h
  simp only [rep, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)

theorem rep_setWidth {n : Nat} (h : n ≤ 64) (a : BitVec n) : (rep a).setWidth n = a := by
  simp only [rep, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem zxW_toNat {n : Nat} (h : n ≤ 64) (x : W) : (zxW n x).toNat = x.toNat % 2 ^ n := by
  unfold zxW
  split
  · rename_i hn
    have h1 : 2 ^ n - 1 < 2 ^ 64 := by have := Nat.pow_lt_pow_right (by decide : 1 < 2) hn; omega
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.and_two_pow_sub_one_eq_mod]
  · have : n = 64 := by omega
    subst this; exact (Nat.mod_eq_of_lt x.isLt).symm

/-- The and-mask is truncation to n bits, read back zero-extended. -/
theorem zxW_eq {n : Nat} (h : n ≤ 64) (x : W) : zxW n x = (x.setWidth n).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [zxW_toNat h, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos n); have := pow_le64 h
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ n) (by omega)]

theorem zx_rep {n : Nat} (h : n ≤ 64) (a : BitVec n) : zxW n (rep a) = rep a := by
  rw [zxW_eq h, rep_setWidth h]; rfl

/-! ## `bin`: add, sub, mul (imul's low 64 bits), and, or, xor -/
theorem zx_add {n : Nat} (h : n ≤ 64) (a b : BitVec n) : zxW n (rep a + rep b) = rep (a + b) := by
  rw [zxW_eq h, BitVec.setWidth_add _ _ h, rep_setWidth h, rep_setWidth h]; rfl

theorem zx_mul {n : Nat} (h : n ≤ 64) (a b : BitVec n) : zxW n (rep a * rep b) = rep (a * b) := by
  rw [zxW_eq h, BitVec.setWidth_mul _ _ h, rep_setWidth h, rep_setWidth h]; rfl

theorem zx_and {n : Nat} (h : n ≤ 64) (a b : BitVec n) : zxW n (rep a &&& rep b) = rep (a &&& b) := by
  rw [zxW_eq h, BitVec.setWidth_and, rep_setWidth h, rep_setWidth h]; rfl

theorem zx_or {n : Nat} (h : n ≤ 64) (a b : BitVec n) : zxW n (rep a ||| rep b) = rep (a ||| b) := by
  rw [zxW_eq h, BitVec.setWidth_or, rep_setWidth h, rep_setWidth h]; rfl

theorem zx_xor {n : Nat} (h : n ≤ 64) (a b : BitVec n) : zxW n (rep a ^^^ rep b) = rep (a ^^^ b) := by
  rw [zxW_eq h, BitVec.setWidth_xor, rep_setWidth h, rep_setWidth h]; rfl

/-- The wrap below 2⁶⁴ is invisible below 2ⁿ: 2ⁿ divides 2⁶⁴ − 2ⁿ. -/
theorem mod_sub_pow {n : Nat} (h : n ≤ 64) (a b : Nat) (hb : b < 2 ^ n) :
    (2 ^ 64 - b + a) % 2 ^ n = (2 ^ n - b + a) % 2 ^ n := by
  have hQ : 2 ^ n * 2 ^ (64 - n) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hk : 2 ^ n * (2 ^ (64 - n) - 1) = 2 ^ 64 - 2 ^ n := by rw [Nat.mul_sub_one, hQ]
  have := pow_le64 h
  rw [show 2 ^ 64 - b + a = (2 ^ n - b + a) + 2 ^ n * (2 ^ (64 - n) - 1) by rw [hk]; omega,
    Nat.add_mul_mod_self_left]

theorem zx_sub {n : Nat} (h : n ≤ 64) (a b : BitVec n) : zxW n (rep a - rep b) = rep (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [zxW_toNat h, rep_toNat h, BitVec.toNat_sub]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
  exact mod_sub_pow h _ _ b.isLt

/-! ## `un`: neg, not -/
theorem zx_neg {n : Nat} (h : n ≤ 64) (a : BitVec n) : zxW n (-rep a) = rep (-a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [zxW_toNat h, rep_toNat h, BitVec.toNat_neg]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
  simpa using mod_sub_pow h 0 a.toNat a.isLt

theorem zx_not {n : Nat} (h : n ≤ 64) (a : BitVec n) : zxW n (~~~rep a) = rep (~~~a) := by
  rw [zxW_eq h, BitVec.setWidth_not h, rep_setWidth h]; rfl

/-! ## The general form (DECLARATIONS-S3 Addendum 18): S2 reads an operand word at `bits n` by `setWidth n` (`decW`), so the
operands are ANY words, and the lemmas the simulation cites say so. Add. 17's forms above are the case x = rep a, y = rep b. -/

/-- §2's binary operators as S3 emits them: the 64-bit register form (`binOp`), before `zx`. -/
def binW : VIRL2.Bin → W → W → W
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y

/-- §2's unary operators as S3 emits them (`unOp`), before `zx`. -/
def unW : VIRL2.Un → W → W
  | .neg, x => -x
  | .not, x => ~~~x

/-- **zx_bin.** For ANY words x and y, the 64-bit operation followed by `zx n` is the representation of the n-bit operation on
    their low n bits. -/
theorem zx_bin {n : Nat} (h : n ≤ 64) (o : VIRL2.Bin) (x y : W) :
    zxW n (binW o x y) = rep (o.ap (x.setWidth n) (y.setWidth n)) := by
  rw [zxW_eq h]
  cases o <;> simp only [binW, VIRL2.Bin.ap, rep]
  · rw [BitVec.setWidth_add _ _ h]
  · rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h, ← BitVec.sub_eq_add_neg]
  · rw [BitVec.setWidth_mul _ _ h]
  · rw [BitVec.setWidth_and]
  · rw [BitVec.setWidth_or]
  · rw [BitVec.setWidth_xor]

/-! ## The one-operand classes that need no premise (Addendum 19): `trunc` and `ofInt`, by `zx`, on ANY word -/

/-- `trunc p`: the load's low `hi` bits cut to `lo` are its low `lo` bits. -/
theorem zx_trunc {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ 64) (x : W) : zxW lo x = rep ((x.setWidth hi).setWidth lo) := by
  rw [zxW_eq (by omega), BitVec.setWidth_setWidth_of_le _ hl]; rfl

/-- An integer read at n ≤ 64 bits is its 64-bit reading cut to n bits. -/
theorem ofInt_setWidth64 {n : Nat} (h : n ≤ 64) (z : Int) : BitVec.ofInt n z = (BitVec.ofInt 64 z).setWidth n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
  have h0 : (0 : Int) ≤ z % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  rw [← Int.emod_emod_of_dvd z hd, Int.toNat_emod h0 (by omega), Int.toNat_natCast]

/-- `ofInt w`: S2 reads the word as the integer `toInt x`; `zx w` is that integer's w-bit representation. -/
theorem zx_ofInt {n : Nat} (h : n ≤ 64) (x : W) : zxW n x = rep (BitVec.ofInt n x.toInt) := by
  rw [zxW_eq h, ofInt_setWidth64 h, BitVec.ofInt_toInt]; rfl

/-! ## `sx` (Addendum 20): `shl` then `sar` by 64 − n leaves the low n bits sign-extended, on ANY word -/

/-- The word `sx` leaves: for n < 64, x shifted left then arithmetically right by 64 − n; x itself at 64. -/
def sxW (n : Nat) (x : W) : W := if n < 64 then (x <<< (64 - n)).sshiftRight (64 - n) else x

theorem sxW_eq {n : Nat} (h : n ≤ 64) (hn : 0 < n) (x : W) : sxW n x = (x.setWidth n).signExtend 64 := by
  unfold sxW
  split
  · rename_i hlt
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    by_cases hin : i < n
    · have h1 : 64 - n + i < 64 := by omega
      have h2 : ¬ (64 - n + i < 64 - n) := by omega
      have h3 : 64 - n + i - (64 - n) = i := by omega
      simp [h1, h2, h3, hin, hi, show ¬ (64 ≤ i) by omega]
    · have h1 : ¬ (64 - n + i < 64) := by omega
      have h4 : ¬ (63 < 64 - n) := by omega
      have h5 : 64 - 1 - (64 - n) = n - 1 := by omega
      simp [h1, h4, h5, hin, hi, show ¬ (64 ≤ i) by omega, show n - 1 < n by omega]
  · have : n = 64 := by omega
    subst this; simp

/-- `toIntS`: the answer word `ofInt 64 (toInt x[n])` is what `sx` leaves. -/
theorem sx_toIntS {n : Nat} (h : n ≤ 64) (hn : 0 < n) (x : W) : sxW n x = BitVec.ofInt 64 (x.setWidth n).toInt :=
  sxW_eq h hn x

/-- `sext`: `sx lo` then `zx hi` is the representation of the low lo bits sign-extended to hi. -/
theorem zx_sext {lo hi : Nat} (hlo : 0 < lo) (hl : lo ≤ 64) (hh : hi ≤ 64) (x : W) :
    zxW hi (sxW lo x) = rep ((x.setWidth lo).signExtend hi) := by
  rw [sxW_eq hl hlo, zxW_eq hh]
  simp only [BitVec.signExtend, rep]
  rw [← ofInt_setWidth64 hh]

/-! ## The classes that need the representation invariant (Addendum 21): the word is ZERO-EXTENDED at the source width -/

/-- `zext p`: a word zero-extended at lo is its own zero-extension through hi. -/
theorem rep_zext {lo hi : Nat} (hl : lo ≤ hi) (x : W) (hx : (x.setWidth lo).setWidth 64 = x) :
    rep ((x.setWidth lo).setWidth hi) = x := by
  conv => rhs; rw [← hx]
  apply BitVec.eq_of_toNat_eq
  simp only [rep, BitVec.toNat_setWidth]
  have h1 : x.toNat % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ lo ≤ 2 ^ hi := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ lo) (b := 2 ^ hi) (by omega)]

/-- `toIntU v`: a word zero-extended at n is the 64-bit reading of its low n bits as a natural number. -/
theorem rep_toIntU {n : Nat} (x : W) (hx : (x.setWidth n).setWidth 64 = x) :
    BitVec.ofInt 64 ((x.setWidth n).toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact hx

/-! ## `cmp` (Addendum 22): the raw comparisons on zero-extended words; the signed ones on `sx`'d words -/

theorem canon_toNat {n : Nat} (h : n ≤ 64) {x : W} (hx : (x.setWidth n).setWidth 64 = x) : x.toNat = (x.setWidth n).toNat := by
  conv => lhs; rw [← hx]
  exact rep_toNat h _

theorem canon_eq {n : Nat} {x y : W} (hx : (x.setWidth n).setWidth 64 = x) (hy : (y.setWidth n).setWidth 64 = y) :
    (x = y) ↔ (x.setWidth n = y.setWidth n) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [← hx, ← hy, h]

theorem sx_toInt {n : Nat} (h : n ≤ 64) (hn : 0 < n) (x : W) : (sxW n x).toInt = (x.setWidth n).toInt := by
  rw [sxW_eq h hn, BitVec.toInt_signExtend_of_le h]

/-! ## The shifts (Addendum 23) -/

/-- **zx_shl.** `shl` by any k, then `zx n`, is the representation of the low n bits shifted left by k, on ANY word x. -/
theorem zx_shl {n : Nat} (h : n ≤ 64) (x : W) (k : Nat) : zxW n (x <<< k) = rep ((x.setWidth n) <<< k) := by
  rw [zxW_eq h]
  simp only [rep]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases hin : i < n
  · by_cases hik : i < k
    · simp [hin, hik, hi]
    · have h1 : i - k < n := by omega
      simp [hin, hik, hi, h1]
  · simp [hin]

/-- **zx_lshr** (Addendum 24). `shr` by any k, then `zx n`, on a word ZERO-EXTENDED at n: the low n bits shifted right by k. -/
theorem zx_lshr {n : Nat} (h : n ≤ 64) (x : W) (hx : (x.setWidth n).setWidth 64 = x) (k : Nat) :
    zxW n (x >>> k) = rep ((x.setWidth n) >>> k) := by
  apply BitVec.eq_of_toNat_eq
  rw [zxW_toNat h, rep_toNat h, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, canon_toNat h hx,
    Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))

/-- **zx_ashr** (Addendum 25). `sx n`, then `sar` by any k, then `zx n`, on ANY word x: the low n bits shifted right
    arithmetically by k. -/
theorem zx_ashr {n : Nat} (hn : 0 < n) (h : n ≤ 64) (x : W) (k : Nat) :
    zxW n ((sxW n x).sshiftRight k) = rep ((x.setWidth n).sshiftRight k) := by
  rw [sxW_eq h hn, zxW_eq h]
  simp only [rep]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
  by_cases hin : i < n
  · have hi64 : ¬ (64 ≤ i) := by omega
    have hni : ¬ (n ≤ i) := by omega
    by_cases hkn : k + i < n
    · have h1 : k + i < 64 := by omega
      simp [hin, hi, hkn, h1, hi64, hni]
    · by_cases hk64 : k + i < 64
      · simp [hin, hi, hkn, hk64, hi64, hni]
      · by_cases h63 : 63 < n
        · have : n = 64 := by omega
          subst this
          simp [hin, hkn, hi64]
        · simp [hin, hi, hkn, hk64, hi64, hni, h63]
  · simp [hin]

/-! ## The unsigned division (Addendum 26): both operands zero-extended -/

/-- A zero-extended word is 0 exactly when its low n bits are. -/
theorem canon_zero {n : Nat} {y : W} (hy : (y.setWidth n).setWidth 64 = y) : y = 0 ↔ y.setWidth n = 0 := by
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← hy, h]; simp

/-- **rep_udiv.** `div`'s quotient word of two zero-extended words is the representation of the w-bit quotient. -/
theorem rep_udiv {n : Nat} (h : n ≤ 64) {x y : W} (hx : (x.setWidth n).setWidth 64 = x)
    (hy : (y.setWidth n).setWidth 64 = y) :
    BitVec.ofNat 64 (x.toNat / y.toNat) = rep ((x.setWidth n) / (y.setWidth n)) := by
  apply BitVec.eq_of_toNat_eq
  rw [rep_toNat h, BitVec.toNat_udiv, BitVec.toNat_ofNat, canon_toNat h hx, canon_toNat h hy]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le (BitVec.isLt _) (pow_le64 h)))

/-- **rep_umod.** `div`'s remainder word of two zero-extended words is the representation of the w-bit remainder. -/
theorem rep_umod {n : Nat} (h : n ≤ 64) {x y : W} (hx : (x.setWidth n).setWidth 64 = x)
    (hy : (y.setWidth n).setWidth 64 = y) :
    BitVec.ofNat 64 (x.toNat % y.toNat) = rep ((x.setWidth n) % (y.setWidth n)) := by
  apply BitVec.eq_of_toNat_eq
  rw [rep_toNat h, BitVec.toNat_umod, BitVec.toNat_ofNat, canon_toNat h hx, canon_toNat h hy]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le (BitVec.isLt _) (pow_le64 h)))

/-! ## `nuw` (Addendum 27) -/

/-- **rep_subnuw.** With no borrow, the word difference of two representations is the representation of the difference. -/
theorem rep_subnuw {n : Nat} (h : n ≤ 64) (a b : BitVec n) (hab : b.toNat ≤ a.toNat) : rep a - rep b = rep (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : rep b ≤ rep a := BitVec.le_def.mpr (by rw [rep_toNat h, rep_toNat h]; exact hab)
  rw [BitVec.toNat_sub_of_le h1, rep_toNat h, rep_toNat h, rep_toNat h, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]

/-- **rep_add_nowrap.** With no carry out of n bits, the word sum of two representations is the representation of the sum. -/
theorem rep_add_nowrap {n : Nat} (h : n ≤ 64) (a b : BitVec n) (hab : a.toNat + b.toNat < 2 ^ n) :
    rep a + rep b = rep (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, rep_toNat h, rep_toNat h, rep_toNat h, BitVec.toNat_add_of_lt hab]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hab (pow_le64 h))

/-- **rep_mul_nowrap** (Addendum 28). With no carry out of n bits, the word product of two representations is the representation
    of the product. -/
theorem rep_mul_nowrap {n : Nat} (h : n ≤ 64) (a b : BitVec n) (hab : a.toNat * b.toNat < 2 ^ n) :
    rep a * rep b = rep (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, rep_toNat h, rep_toNat h, rep_toNat h, BitVec.toNat_mul_of_lt hab]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hab (pow_le64 h))

/-- `nuwFit`'s test: a word shifted right by n is zero exactly when it is below 2^n. -/
theorem nuw_fit_iff (v : W) (n : Nat) : v >>> n = 0 ↔ v.toNat < 2 ^ n := by
  have hv : (v >>> n).toNat = v.toNat / 2 ^ n := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    have h0 : (v >>> n).toNat = 0 := by rw [h]; rfl
    rw [hv] at h0
    exact Nat.lt_of_not_le (fun hc => by have := Nat.div_pos hc (Nat.two_pow_pos n); omega)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hv, Nat.div_eq_of_lt h]; rfl

/-- **zx_un.** The same for neg and not, on ANY word x. -/
theorem zx_un {n : Nat} (h : n ≤ 64) (o : VIRL2.Un) (x : W) : zxW n (unW o x) = rep (o.ap (x.setWidth n)) := by
  rw [zxW_eq h]
  cases o <;> simp only [unW, VIRL2.Un.ap, rep]
  · rw [BitVec.setWidth_neg_of_le h]
  · rw [BitVec.setWidth_not h]

/-! ## The signed checks (Addendum 29): `sx`'s fit test, and the exact operation below 2^32 -/

/-- `sx n` keeps the low n bits. -/
theorem sx_setWidth {n : Nat} (h : n ≤ 64) (hn : 0 < n) (x : W) : (sxW n x).setWidth n = x.setWidth n := by
  rw [sxW_eq h hn]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

/-- **sx_fit.** A word is unchanged by `sx n` exactly when its signed reading fits n bits. Generic in 0 < n ≤ 64. -/
theorem sx_fit {n : Nat} (h : n ≤ 64) (hn : 0 < n) (r : W) : sxW n r = r ↔ VIRL2.fitsS n r.toInt = true := by
  have hb : (sxW n r).toInt = r.toInt.bmod (2 ^ n) := by
    rw [sx_toInt h hn, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod r,
      Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h)]
  have hP : ((2 ^ n : Nat) : Int) = 2 * (2 : Int) ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show ((2 ^ (k + 1) : Nat) : Int) = ((2 * 2 ^ (k + 1 - 1) : Nat) : Int)
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  constructor
  · intro he
    have hz : r.toInt.bmod (2 ^ n) = r.toInt := by rw [← hb, he]
    have h1 := Int.le_bmod (x := r.toInt) (Nat.two_pow_pos n)
    have h2 := Int.bmod_lt (x := r.toInt) (Nat.two_pow_pos n)
    rw [hz] at h1 h2
    simp only [VIRL2.fitsS, decide_eq_true_eq]
    omega
  · intro hf
    simp only [VIRL2.fitsS, decide_eq_true_eq] at hf
    apply BitVec.eq_of_toInt_eq
    rw [hb]
    exact Int.bmod_eq_of_le (by omega) (by omega)

/-- §3's exact integer operation for the three `nsw` checks. -/
def nswZ : VIRL2.Bin → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | _, _, _ => 0

/-- The operators with an `nsw` check: add, sub, mul. -/
def nswOp : VIRL2.Bin → Bool
  | .add | .sub | .mul => true
  | _ => false

theorem int_two_pow_le {i j : Nat} (h : i ≤ j) : (2 : Int) ^ i ≤ 2 ^ j := by
  show ((2 ^ i : Nat) : Int) ≤ ((2 ^ j : Nat) : Int)
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem nsw_add_exact {n : Nat} (h : n ≤ 32) (a b : BitVec n) {X Y : W} (hX : X.toInt = a.toInt)
    (hY : Y.toInt = b.toInt) : (X + Y).toInt = a.toInt + b.toInt := by
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt b
  have h4 := BitVec.toInt_lt (x := b)
  have h5 := int_two_pow_le (show n - 1 ≤ 31 by omega)
  have h6 : (2 : Int) ^ 31 * 4 ≤ 2 ^ 63 := by decide
  have h7 : (2 : Int) ^ (64 - 1) = 2 ^ 63 := rfl
  have hno : ¬ (BitVec.saddOverflow X Y = true) := by
    simp only [BitVec.saddOverflow, hX, hY, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [BitVec.toInt_add_of_not_saddOverflow hno, hX, hY]

theorem nsw_sub_exact {n : Nat} (h : n ≤ 32) (a b : BitVec n) {X Y : W} (hX : X.toInt = a.toInt)
    (hY : Y.toInt = b.toInt) : (X - Y).toInt = a.toInt - b.toInt := by
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt b
  have h4 := BitVec.toInt_lt (x := b)
  have h5 := int_two_pow_le (show n - 1 ≤ 31 by omega)
  have h6 : (2 : Int) ^ 31 * 4 ≤ 2 ^ 63 := by decide
  have h7 : (2 : Int) ^ (64 - 1) = 2 ^ 63 := rfl
  have hno : ¬ (BitVec.ssubOverflow X Y = true) := by
    simp only [BitVec.ssubOverflow, hX, hY, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [BitVec.toInt_sub_of_not_ssubOverflow hno, hX, hY]

theorem nsw_mul_exact {n : Nat} (h : n ≤ 32) (a b : BitVec n) {X Y : W} (hX : X.toInt = a.toInt)
    (hY : Y.toInt = b.toInt) : (X * Y).toInt = a.toInt * b.toInt := by
  have h1 := BitVec.le_toInt_mul_toInt (x := a) (y := b)
  have h2 := BitVec.toInt_mul_toInt_le (x := a) (y := b)
  have h3 := int_two_pow_le (show n * 2 - 2 ≤ 62 by omega)
  have h6 : (2 : Int) ^ 62 * 2 ≤ 2 ^ 63 := by decide
  have h7 : (2 : Int) ^ (64 - 1) = 2 ^ 63 := rfl
  have hno : ¬ (BitVec.smulOverflow X Y = true) := by
    simp only [BitVec.smulOverflow, hX, hY, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [BitVec.toInt_mul_of_not_smulOverflow hno, hX, hY]

/-- **nsw_exact.** At w ≤ 32, on words whose signed readings are those of two w-bit values, the 64-bit add, sub or mul reads as the
    exact integer operation: nothing overflows 64 signed bits. -/
theorem nsw_exact {n : Nat} (h : n ≤ 32) {o : VIRL2.Bin} (ho : nswOp o = true) (a b : BitVec n) {X Y : W}
    (hX : X.toInt = a.toInt) (hY : Y.toInt = b.toInt) : (binW o X Y).toInt = nswZ o a.toInt b.toInt := by
  cases o
  · exact nsw_add_exact h a b hX hY
  · exact nsw_sub_exact h a b hX hY
  · exact nsw_mul_exact h a b hX hY
  all_goals simp [nswOp] at ho

/-- At 64, a word's low 64 bits are the word. -/
theorem toInt_setWidth_of_eq {n : Nat} (h : n = 64) (x : W) : (x.setWidth n).toInt = x.toInt := by
  subst h; rw [BitVec.setWidth_eq]

/-! ## The signed division (Addendum 30): the guard is `sdivBad`; the values -/

/-- **sx_eq_iff.** `sx n` of any word equals V exactly when the low n bits equal c, whenever V and c read as one integer. -/
theorem sx_eq_iff {n : Nat} (h : n ≤ 64) (hn : 0 < n) (x V : W) (c : BitVec n) (hc : V.toInt = c.toInt) :
    sxW n x = V ↔ x.setWidth n = c := by
  rw [← BitVec.toInt_inj, ← BitVec.toInt_inj, sx_toInt h hn, hc]

/-- The guard's zero test: `(M XOR A) OR (NOT B)` is zero exactly when A = M and B is all ones. -/
theorem sdiv_guard_zero (M A B : W) : (M ^^^ A) ||| ~~~B = 0 ↔ A = M ∧ B = BitVec.allOnes 64 := by
  constructor
  · intro h0
    obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.mp h0
    refine ⟨(BitVec.xor_eq_zero_iff.mp h1).symm, ?_⟩
    have h3 := congrArg (fun v : W => ~~~v) h2
    simpa using h3
  · rintro ⟨rfl, rfl⟩
    simp

/-- **intMinW_toInt.** The guard's constant reads as INT_MIN at w: −2^(w−1). -/
theorem intMinW_toInt (w : VIRL2.Width) : (intMinW w).toInt = -(2 ^ (w.n - 1)) := by
  have hw : w.n ≤ 64 := by cases w <;> decide
  have h1 := int_two_pow_le (show w.n - 1 ≤ 63 by omega)
  have h2 : (0 : Int) < 2 ^ (w.n - 1) := by
    show ((0 : Nat) : Int) < ((2 ^ (w.n - 1) : Nat) : Int)
    exact Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  have h7 : (2 : Int) ^ (64 - 1) = 2 ^ 63 := rfl
  unfold intMinW
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

/-- `zx n` of the 64-bit reading of an integer is the representation of its n-bit reading. -/
theorem zx_ofInt64 {n : Nat} (h : n ≤ 64) (z : Int) : zxW n (BitVec.ofInt 64 z) = rep (BitVec.ofInt n z) := by
  rw [zxW_eq h, ← ofInt_setWidth64 h]; rfl

/-- §3's `sdivBad` is false: a non-zero divisor, and not INT_MIN / −1. -/
theorem sdivBad_false {n : Nat} {a b : BitVec n} (h : VIRL2.sdivBad a b = false) :
    b ≠ 0 ∧ ¬ (a = BitVec.intMin n ∧ b = BitVec.allOnes n) := by
  simp only [VIRL2.sdivBad, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  exact ⟨h.1, fun ⟨ha, hb⟩ => h.2.elim (fun h' => h' ha) (fun h' => h' hb)⟩

/-- Not INT_MIN / −1, in core's form. -/
theorem sdiv_ne_or_ne {n : Nat} {a b : BitVec n} (hb : ¬ (a = BitVec.intMin n ∧ b = BitVec.allOnes n)) :
    a ≠ BitVec.intMin n ∨ b ≠ -1#n := by
  rw [BitVec.neg_one_eq_allOnes]
  by_cases ha : a = BitVec.intMin n
  · exact Or.inr (fun hb' => hb ⟨ha, hb'⟩)
  · exact Or.inl ha

/-- **rep_sdiv.** Away from INT_MIN / −1, the w-bit signed quotient is the n-bit reading of the truncated integer quotient. -/
theorem rep_sdiv {n : Nat} (h : n ≤ 64) (a b : BitVec n) (hb : ¬ (a = BitVec.intMin n ∧ b = BitVec.allOnes n)) :
    rep (a.sdiv b) = zxW n (BitVec.ofInt 64 (a.toInt.tdiv b.toInt)) := by
  rw [zx_ofInt64 h, ← BitVec.toInt_sdiv_of_ne_or_ne a b (sdiv_ne_or_ne hb), BitVec.ofInt_toInt]

/-- **rep_srem.** The w-bit signed remainder is the n-bit reading of the truncated integer remainder. -/
theorem rep_srem {n : Nat} (h : n ≤ 64) (a b : BitVec n) :
    rep (a.srem b) = zxW n (BitVec.ofInt 64 (a.toInt.tmod b.toInt)) := by
  rw [zx_ofInt64 h, ← BitVec.toInt_srem, BitVec.ofInt_toInt]

/-- x86lean writes a quotient as `ofNat 64 ((z % 2^64).toNat)`: that is `ofInt 64 z`. -/
theorem ofNat_emod_toNat (z : Int) : BitVec.ofNat 64 ((z % (2 ^ 64 : Int)).toNat) = BitVec.ofInt 64 z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h0 : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
  have h1 : z % (2 ^ 64 : Int) < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have e : (((z % (2 ^ 64 : Int)).toNat : Nat) : Int) = z % (2 ^ 64 : Int) := Int.toNat_of_nonneg h0
  show (z % (2 ^ 64 : Int)).toNat % 2 ^ 64 = (z % (2 ^ 64 : Int)).toNat
  exact Nat.mod_eq_of_lt (by omega)

end S3
