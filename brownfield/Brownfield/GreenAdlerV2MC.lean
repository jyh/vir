/-
  STATUS-vir row 534 stage 2 (PREDICTIONS-ADLER-VALUE-2): adler32_z's VALUE on the `len < 16` path (len = 0, 2 … 15), over T's
  UNMODIFIED term, with NO precondition on adler. Blocks 0 → 6 → 8 → 9 → the loop 10/11 → 12 → (13) → 14 → 30.
  The loop's invariant at j bytes read is linear in j: adler = a0 + sumA j and sum2 = b0 + sumB a0 j (the spec's sums as opaque
  atoms, stepped by `show`), with two no-wrap bounds. Block 12's one subtraction is the residue because
  adler ≤ 65535 + 15 · 255 < 2 · 65521. Block 14 reduces sum2 by a true `urem`.
-/
import Brownfield.GreenAdlerV1MC

namespace Brownfield.MC
open VIRC VIRL1 VIRL2

/-- VB6 (controls/adler-value-2/out.txt): the native C at a0 = b0 = 65535 (both halves invalid), len 0 and len 15 of 255. -/
example : adlerVal 4294967295 (fun _ => 0) 0 0 = 917518 := by decide
example : adlerVal 4294967295 (fun _ => 255) 0 15 = 2020085503 := by decide

section
variable (b : Int) (L : Nat) (f : Int → Int)

/-- `MOD28(sum2)` (a true urem), then `return adler | (sum2 << 16)`. -/
theorem w14 (A B : Nat) (hA : A < 65521) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (had : ad.toNat = A) (hs2 : s2.toNat % 65521 = B) : TV b L f (packV A B) 14 a l rv ad la s2 n o := by
  have hu : (s2 % 65521#64).toNat = B := by rw [BitVec.toNat_umod]; simpa using hs2
  unfold TV; refine goA 14 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (v30 b L f (packV A B) _ _ _ _ _ _ _ _ ?_) rfl rfl
  show ad ||| (s2 % 65521#64) <<< 16 = BitVec.ofNat 64 (B * 65536 + A)
  rw [pack16 ad (s2 % 65521#64) (by omega) (by omega), hu, had]

/-- `adler -= BASE` after the short loop. -/
theorem w13 (A B : Nat) (hA : A < 65521) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (had1 : 65521 ≤ ad.toNat) (had2 : ad.toNat - 65521 = A) (hs2 : s2.toNat % 65521 = B) :
    TV b L f (packV A B) 13 a l rv ad la s2 n o := by
  unfold TV; refine goA 13 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (w14 b L f A B hA _ _ _ _ _ _ _ _ ?_ hs2) rfl rfl
  show (ad - 65521#64).toNat = A
  rw [toNat_sub64 ad 65521 (by omega) had1]; omega

/-- `if (adler >= BASE)` after the short loop: a VALUE branch, whose one subtraction is the residue as adler < 2 · BASE. -/
theorem w12 (A B : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (hadb : ad.toNat < 2 * 65521)
    (hA : ad.toNat % 65521 = A) (hB : s2.toNat % 65521 = B) : TV b L f (packV A B) 12 a l rv ad la s2 n o := by
  unfold TV; refine goA 12 rfl rfl rfl ?_; vrunV FatA_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hc' : 65521 ≤ ad.toNat := of_decide_eq_true hc
    exact jA (w13 b L f A B (by omega) _ _ _ _ _ _ _ _ hc' (by omega) hB) rfl rfl
  · have hc' : ¬ 65521 ≤ ad.toNat := of_decide_eq_false hc
    exact jA (w14 b L f A B (by omega) _ _ _ _ _ _ _ _ (by omega) hB) rfl rfl

/-- The short path's `while (len--)` (blocks 10, 11) at j bytes read: the prefix sums, and two linear no-wrap bounds. -/
theorem w10 (A B len : Nat) (hL : len ≤ L) (hlen : len < 16) (a0 b0 : Nat) (hA : (a0 + sumA f b len) % 65521 = A)
    (hB : (b0 + sumB a0 f b len) % 65521 = B) (a l rv : BitVec 64) (n : BitVec 32) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      ad.toNat = a0 + sumA f b j → s2.toNat = b0 + sumB a0 f b j → ad.toNat ≤ 65535 + 255 * j →
      s2.toNat ≤ 65535 + 70000 * j → TV b L f (packV A B) 10 a l rv ad la s2 n o := by
  intro k
  induction k with
  | zero =>
    intro ad la s2 o j hk hoj hinv had hs2 hadb hs2b
    obtain rfl : j = len := by omega
    unfold TV; refine goA 10 rfl rfl rfl ?_; vrunV FatA_subst
    refine jA (w12 b L f A B _ _ _ _ _ _ _ _ ?_ ?_ ?_) rfl rfl
    all_goals omega
  | succ k ih =>
    intro ad la s2 o j hk hoj hinv had hs2 hadb hs2b
    subst hoj
    have hd : (BitVec.ofInt 8 (f (b + j))).toNat < 256 := (BitVec.ofInt 8 (f (b + j))).isLt
    have hz : (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j)))).toNat =
        ad.toNat + (BitVec.ofInt 8 (f (b + j))).toNat := toNat_add_zext8w _ _ (by omega)
    have hs : (s2 + (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j))))).toNat =
        s2.toNat + (ad.toNat + (BitVec.ofInt 8 (f (b + j))).toNat) := by
      rw [toNat_add64 _ _ (by omega), hz]
    unfold TV; refine goA 10 rfl rfl rfl ?_; vrunV FatA_subst
    refine goA 11 rfl rfl rfl ?_; vrunV FatA_subst
    refine jA (ih _ _ _ _ (j + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show (j : Int) + 1 = ((j + 1 : Nat) : Int)
      omega
    · show j + 1 + (la + 18446744073709551615#64).toNat = len
      rw [toNat_dec64 la (by omega)]; omega
    · show (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j)))).toNat = a0 + (sumA f b j + byteN (f (b + (j : Nat))))
      unfold byteN; omega
    · show (s2 + (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j))))).toNat
        = b0 + (sumB a0 f b j + (a0 + (sumA f b j + byteN (f (b + (j : Nat))))))
      unfold byteN; omega
    · show (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j)))).toNat ≤ 65535 + 255 * (j + 1)
      omega
    · show (s2 + (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j))))).toNat ≤ 65535 + 70000 * (j + 1)
      omega

/-- Block 0 with len ≠ 1, the folded null test (6), `len < 16` (8), and into the short loop (9 → 10) at j = 0. -/
theorem w0 (A B len : Nat) (hlen : len < 16) (hl1 : len ≠ 1) (hL : len ≤ L) (a l rv ad la s2 : BitVec 64) (n : BitVec 32)
    (o : Int) (hl : l.toNat = len) (hA : (a.toNat % 65536 + sumA f b len) % 65521 = A)
    (hB : (a.toNat / 65536 % 65536 + sumB (a.toNat % 65536) f b len) % 65521 = B) :
    TV b L f (packV A B) 0 a l rv ad la s2 n o := by
  have hlo := toNat_lo16 a
  have hhi := toNat_hi16 a
  unfold TV; refine goA 0 rfl rfl rfl ?_; vrunV FatA_subst
  refine goA 6 rfl rfl rfl ?_; vrunV FatA_subst
  refine goA 8 rfl rfl rfl ?_; vrunV FatA_subst
  refine goA 9 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (w10 b L f A B len hL hlen (a.toNat % 65536) (a.toNat / 65536 % 65536) hA hB _ _ _ _ len _ _ _ _ 0
    ?_ ?_ ?_ ?_ ?_ ?_ ?_) rfl rfl
  · show len = l.toNat; omega
  · show (0 : Int) = ((0 : Nat) : Int); rfl
  · show 0 + l.toNat = len; omega
  · show (a &&& 65535#64).toNat = a.toNat % 65536 + 0; omega
  · show ((a >>> 16) &&& 65535#64).toNat = a.toNat / 65536 % 65536 + 0; omega
  · show (a &&& 65535#64).toNat ≤ 65535 + 255 * 0; omega
  · show ((a >>> 16) &&& 65535#64).toNat ≤ 65535 + 70000 * 0; omega

end

/-- adler32_z's VALUE on the short path (len = 0, 2 … 15): for EVERY 64-bit adler (no precondition on either half) and every
  cell contents f, from a region of at least len cells at buf, no run faults, and every finishing run returns zlib's Adler-32 of
  the len cells continued from adler (AdlerSpec's `adlerVal`) and leaves the region unchanged. buf is NON-NULL: it holds a
  capability (T's ASSUMED NON-NULL, C2: block 6's `buf == Z_NULL` test is folded to false). At buf = Z_NULL the C returns 1
  (zlib's initial-value call), and this theorem says nothing there (READ-534-2 F1). -/
theorem adler_value_short (adler b : Int) (L : Nat) (f : Int → Int) (len : Nat) (hlen : len < 16) (hl1 : len ≠ 1)
    (hL : len ≤ L) :
    Triple (RegionAt b L f) (eAdler adler b len)
      (PostV b L f (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len))) := by
  rw [eAdler_eq]
  vrunV FatA_subst
  refine jA (w0 b L f (adA (BitVec.ofInt 64 adler).toNat f b len % 65521) (adB (BitVec.ofInt 64 adler).toNat f b len % 65521)
    len hlen hl1 hL _ _ _ _ _ _ _ _ ?_ ?_ ?_) rfl rfl
  · show (BitVec.ofInt 64 (len : Int)).toNat = len
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)
  · show ((BitVec.ofInt 64 adler).toNat % 65536 + sumA f b len) % 65521 = adA (BitVec.ofInt 64 adler).toNat f b len % 65521
    rfl
  · show ((BitVec.ofInt 64 adler).toNat / 65536 % 65536 + sumB ((BitVec.ofInt 64 adler).toNat % 65536) f b len) % 65521
      = adB (BitVec.ofInt 64 adler).toNat f b len % 65521
    rfl

end Brownfield.MC

#print axioms Brownfield.MC.w10
#print axioms Brownfield.MC.adler_value_short
