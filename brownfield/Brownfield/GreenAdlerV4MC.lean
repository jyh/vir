/-
  STATUS-vir row 534 stage 4 (PREDICTIONS-ADLER-VALUE-4): adler32_z's tail (blocks 21-29) and the WHOLE value claim, over T's
  UNMODIFIED term. Stage 3's congruence invariant `InvV` carries the tail: after the NMAX loop la < 5552, so every tail byte is
  fewer than 5552 bytes after the last reduction. The tail-16 trip is its own lemma (`y24body`, stage 3's F1). The whole claim
  splits on len: 1 (stage 1), < 16 (stage 2), ≥ 16 (block 0 → 6 → 8 → 15 → `x16` with `H21 := y21`).
-/
import Brownfield.GreenAdlerV3MC

namespace Brownfield.MC
open VIRC VIRL1 VIRL2

section
variable (b : Int) (L : Nat) (f : Int → Int)

/-- Block 29, `return adler | (sum2 << 16)`. -/
theorem y29 (A B : Nat) (hA : A < 65536) (hB : B < 65536) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (had : ad.toNat = A) (hs2 : s2.toNat = B) : TV b L f (packV A B) 29 a l rv ad la s2 n o := by
  unfold TV; refine goA 29 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (v30 b L f (packV A B) _ _ _ _ _ _ _ _ ?_) rfl rfl
  subst had hs2
  exact pack16 ad s2 hA hB

/-- Block 28, `MOD(adler); MOD(sum2)`, at j = len. -/
theorem y28 (A B len a0 b0 js : Nat) (hA : (a0 + sumA f b len) % 65521 = A) (hB : (b0 + sumB a0 f b len) % 65521 = B)
    (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (hI : InvV f b a0 b0 js len ad s2) :
    TV b L f (packV A B) 28 a l rv ad la s2 n o := by
  obtain ⟨h1, h2, -, -⟩ := hI
  have hu := umod65521 ad
  have hv := umod65521 s2
  unfold TV; refine goA 28 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (y29 b L f A B (by omega) (by omega) _ _ _ _ _ _ _ _ ?_ ?_) rfl rfl
  · show (ad % 65521#64).toNat = A; omega
  · show (s2 % 65521#64).toNat = B; omega

/-- The tail's `while (len--)` (blocks 26, 27): one byte a trip, by `inv_step`. -/
theorem y26 (A B len a0 b0 js : Nat) (hlen : len < js + 5552) (hL : len ≤ L) (hA : (a0 + sumA f b len) % 65521 = A)
    (hB : (b0 + sumB a0 f b len) % 65521 = B) (a l rv : BitVec 64) (n : BitVec 32) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len → js ≤ j →
      InvV f b a0 b0 js j ad s2 → TV b L f (packV A B) 26 a l rv ad la s2 n o := by
  intro k
  induction k with
  | zero =>
    intro ad la s2 o j hk hoj hinv hjs hI
    obtain rfl : j = len := by omega
    unfold TV; refine goA 26 rfl rfl rfl ?_; vrunV FatA_subst
    exact jA (y28 b L f A B _ a0 b0 js hA hB _ _ _ _ _ _ _ _ hI) rfl rfl
  | succ k ih =>
    intro ad la s2 o j hk hoj hinv hjs hI
    subst hoj
    unfold TV; refine goA 26 rfl rfl rfl ?_; vrunV FatA_subst
    refine goA 27 rfl rfl rfl ?_; vrunV FatA_subst
    refine jA (ih _ _ _ _ (j + 1) ?_ ?_ ?_ (by omega) (inv_step _ (by omega) hjs (by omega) hI)) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show (j : Int) + 1 = ((j + 1 : Nat) : Int)
      omega
    · show j + 1 + (la + 18446744073709551615#64).toNat = len
      rw [toNat_dec64 la (by omega)]; omega

/-- ONE tail-16 trip (block 24): `len -= 16`, DO16 at o+0 … o+15 and `buf += 16`, into block 23. -/
theorem y24body (A B a0 b0 js j : Nat) (a l rv la ad s2 : BitVec 64) (n : BitVec 32) (hjs : js ≤ j)
    (hm : j + 16 < js + 7000) (hL16 : j + 16 ≤ L) (hI : InvV f b a0 b0 js j ad s2)
    (H23 : ∀ (ad' s2' : BitVec 64) (o' : Int), o' = ((j + 16 : Nat) : Int) → InvV f b a0 b0 js (j + 16) ad' s2' →
      TV b L f (packV A B) 23 a l rv ad' (la - 16#64) s2' n o') :
    TV b L f (packV A B) 24 a l rv ad la s2 n j := by
  unfold TV; refine goA 24 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (H23 _ _ _ ?_ ?_) rfl rfl
  · show (j : Int) + 16 = ((j + 16 : Nat) : Int)
    omega
  · repeat (refine inv_step _ (by omega) (by omega) (by omega) ?_)
    exact hI

/-- The tail's `while (len >= 16)` (blocks 23, 24; exit 25 → 26). -/
theorem y23 (A B len a0 b0 js : Nat) (hlen : len < js + 5552) (hL : len ≤ L) (hA : (a0 + sumA f b len) % 65521 = A)
    (hB : (b0 + sumB a0 f b len) % 65521 = B) (a l rv : BitVec 64) (n : BitVec 32) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len → js ≤ j →
      InvV f b a0 b0 js j ad s2 → TV b L f (packV A B) 23 a l rv ad la s2 n o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ad la s2 o j hk hoj hinv hjs hI
    subst hoj
    unfold TV; refine goA 23 rfl rfl rfl ?_
    by_cases h16 : 16 ≤ la.toNat
    · vrunV FatA_subst
      have hd := toNat_sub64 la 16 (by omega) h16
      exact jA (y24body b L f A B a0 b0 js j a l rv la ad s2 n hjs (by omega) (by omega) hI
        (fun ad' s2' o' ho' hI' => ih _ (by rw [hd]; omega) ad' (la - 16#64) s2' o' (j + 16) rfl ho'
          (by rw [hd]; omega) (by omega) hI')) rfl rfl
    · vrunV FatA_subst
      refine goA 25 rfl rfl rfl ?_; vrunV FatA_subst
      exact jA (y26 b L f A B len a0 b0 js hlen hL hA hB a l rv n _ _ _ _ _ j rfl rfl hinv hjs hI) rfl rfl

/-- Block 21, `if (len)` after the NMAX loop: 0 goes straight to 29 (the values are already reduced), else 22 → the tail. -/
theorem y21 (A B len a0 b0 : Nat) (hL : len ≤ L) (hA : (a0 + sumA f b len) % 65521 = A)
    (hB : (b0 + sumB a0 f b len) % 65521 = B) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (j : Nat)
    (hoj : o = j) (hinv : j + la.toNat = len) (h5552 : la.toNat < 5552) (hI : InvV f b a0 b0 j j ad s2)
    (hR : (ad.toNat < 65521 ∧ s2.toNat < 65521) ∨ 16 ≤ la.toNat) : TV b L f (packV A B) 21 a l rv ad la s2 n o := by
  unfold TV; refine goA 21 rfl rfl rfl ?_
  by_cases h0 : la.toNat = 0
  · vrunV FatA_subst
    obtain ⟨h1, h2, -, -⟩ := hI
    obtain rfl : j = len := by omega
    exact jA (y29 b L f A B (by omega) (by omega) _ _ _ _ _ _ _ _ (by omega) (by omega)) rfl rfl
  · vrunV FatA_subst
    refine goA 22 rfl rfl rfl ?_; vrunV FatA_subst
    exact jA (y23 b L f A B len a0 b0 j (by omega) hL hA hB a l rv n _ _ _ _ _ j rfl hoj hinv (Nat.le_refl j) hI) rfl rfl

/-- Block 0 with len ≥ 16, the folded null test (6), `len < 16` false (8), 15, and into NMAX's loop at j = 0. -/
theorem x0 (A B len : Nat) (h16 : 16 ≤ len) (hL : len ≤ L) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (hl : l.toNat = len) (hA : (a.toNat % 65536 + sumA f b len) % 65521 = A)
    (hB : (a.toNat / 65536 % 65536 + sumB (a.toNat % 65536) f b len) % 65521 = B) :
    TV b L f (packV A B) 0 a l rv ad la s2 n o := by
  have hlo := toNat_lo16 a
  have hhi := toNat_hi16 a
  unfold TV; refine goA 0 rfl rfl rfl ?_; vrunV FatA_subst
  refine goA 6 rfl rfl rfl ?_; vrunV FatA_subst
  refine goA 8 rfl rfl rfl ?_; vrunV FatA_subst
  refine goA 15 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (x16 b L f A B len hL (a.toNat % 65536) (a.toNat / 65536 % 65536) a l _
    (fun ad' la' s2' n' o' j' h1 h2 h3 h4 h5 => y21 b L f A B len _ _ hL hA hB a l _ ad' la' s2' n' o' j' h1 h2 h3 h4 h5)
    len _ _ _ _ _ 0 ?_ ?_ ?_ ?_ ?_) rfl rfl
  · show len = l.toNat; omega
  · show (0 : Int) = ((0 : Nat) : Int); rfl
  · show 0 + l.toNat = len; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show (a &&& 65535#64).toNat % 65521 = (a.toNat % 65536 + 0) % 65521; omega
    · show ((a >>> 16) &&& 65535#64).toNat % 65521 = (a.toNat / 65536 % 65536 + 0) % 65521; omega
    · show (a &&& 65535#64).toNat ≤ 65535 + 255 * (0 - 0); omega
    · show ((a >>> 16) &&& 65535#64).toNat ≤ 65535 + 2000000 * (0 - 0); omega
  · right; show 16 ≤ l.toNat; omega

end

/-- adler32_z's VALUE for len ≥ 16 (through NMAX's loops and the tail), with no precondition on adler. -/
theorem adler_value_long (adler b : Int) (L : Nat) (f : Int → Int) (len : Nat) (h16 : 16 ≤ len) (hlen : len < 2 ^ 64)
    (hL : len ≤ L) :
    Triple (RegionAt b L f) (eAdler adler b len)
      (PostV b L f (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len))) := by
  rw [eAdler_eq]
  vrunV FatA_subst
  refine jA (x0 b L f (adA (BitVec.ofInt 64 adler).toNat f b len % 65521) (adB (BitVec.ofInt 64 adler).toNat f b len % 65521)
    len h16 hL _ _ _ _ _ _ _ _ ?_ ?_ ?_) rfl rfl
  · show (BitVec.ofInt 64 (len : Int)).toNat = len
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlen
  · show ((BitVec.ofInt 64 adler).toNat % 65536 + sumA f b len) % 65521 = adA (BitVec.ofInt 64 adler).toNat f b len % 65521
    rfl
  · show ((BitVec.ofInt 64 adler).toNat / 65536 % 65536 + sumB ((BitVec.ofInt 64 adler).toNat % 65536) f b len) % 65521
      = adB (BitVec.ofInt 64 adler).toNat f b len % 65521
    rfl

/-- adler32_z's VALUE, the WHOLE claim: for every len < 2^64, every 64-bit adler (with b0 < 65521 when len = 1, a sufficient
  bound) and every cell contents f, from a region of at least len cells at buf, no run faults, and every finishing run returns
  zlib's Adler-32 of the len cells continued from adler (AdlerSpec's `adlerVal`) and leaves the region unchanged.
  **buf is NON-NULL:** it holds a capability. This is T's ASSUMED NON-NULL (C2): block 6's `buf == Z_NULL` test is folded to
  false. At buf = Z_NULL the C returns 1 (zlib's initial-value call), and this theorem says nothing there. -/
theorem adler_value (adler b : Int) (L : Nat) (f : Int → Int) (len : Nat) (hlen : len < 2 ^ 64) (hL : len ≤ L)
    (hb0 : len = 1 → (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521) :
    Triple (RegionAt b L f) (eAdler adler b len)
      (PostV b L f (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len))) := by
  by_cases h1 : len = 1
  · subst h1
    exact adler_value1 adler b L f hL (hb0 rfl)
  · by_cases h16 : len < 16
    · exact adler_value_short adler b L f len h16 h1 hL
    · exact adler_value_long adler b L f len (by omega) hlen hL

end Brownfield.MC

#print axioms Brownfield.MC.y23
#print axioms Brownfield.MC.adler_value
