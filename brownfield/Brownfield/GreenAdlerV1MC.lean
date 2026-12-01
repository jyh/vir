/-
  STATUS-vir row 534 stage 1 (PREDICTIONS-ADLER-VALUE-1 VA3-VA4): adler32_z's VALUE on the `len == 1` path, over T's UNMODIFIED
  term, on the block stepper. The path is blocks 0 → 1 → (2) → 3 → (4) → 5 → 30. Each block lemma carries the two halves the
  result will pack (A, B) and the facts that tie the state's adler and sum2 slots to them. The two VALUE branches (block 1:
  adler ≥ 65521; block 3: sum2 ≥ 65521) are split by `ite_cases`, so each arm has its condition.
  The only hypothesis on adler is b0 < 65521: a0 + d ≤ 65,790 < 2 · 65521, so block 1's one subtraction always reduces adler,
  while block 3's one subtraction reduces sum2 only when b0 + adler < 2 · 65521.
  Each value obligation is first `show`n at `BitVec 64` (StepperV's `toNat_add64`: the stepped values have type
  `BitVec Width.w64.n`). Block 0 resets buf's offset to 0, so block 1 is entered at offset 0.
-/
import Brownfield.GreenAdlerMC
import Brownfield.StepperV
import Brownfield.AdlerSpec

namespace Brownfield.MC
open VIRC VIRL1 VIRL2

/-- The value postcondition: the result is R, and the region is unchanged. -/
def PostV (b : Int) (L : Nat) (f : Int → Int) (R : BitVec 64) : Atom₂ → Assn :=
  fun v σ => v = bv R ∧ RegionAt b L f σ

/-- The triple from block k's entry, with the result R. -/
def TV (b : Int) (L : Nat) (f : Int → Int) (R : BitVec 64) (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32)
    (o : Int) : Prop :=
  Triple (RegionAt b L f) (.app FatA (sA k a l rv ad la s2 n o b)) (PostV b L f R)

/-- The result packed from the halves A (adler) and B (sum2). -/
def packV (A B : Nat) : BitVec 64 := BitVec.ofNat 64 (B * 65536 + A)

section
variable (b : Int) (L : Nat) (f : Int → Int)

theorem v30 (R : BitVec 64) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h : rv = R) :
    TV b L f R 30 a l rv ad la s2 n o := by
  unfold TV; refine goR rfl rfl ?_; vnorm FatA_subst
  exact ret_rule' rfl (fun _ hσ => ⟨by subst h; rfl, hσ⟩)

/-- `return adler | (sum2 << 16)`. -/
theorem v5 (A B : Nat) (hA : A < 65536) (hB : B < 65536) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (had : ad.toNat = A) (hs2 : s2.toNat = B) : TV b L f (packV A B) 5 a l rv ad la s2 n o := by
  unfold TV; refine goA 5 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (v30 b L f (packV A B) _ _ _ _ _ _ _ _ ?_) rfl rfl
  subst had hs2
  exact pack16 ad s2 hA hB

/-- `sum2 -= BASE`. -/
theorem v4 (A B : Nat) (hA : A < 65536) (hB : B < 65536) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (had : ad.toNat = A) (hs2 : 65521 ≤ s2.toNat) (hs2' : s2.toNat - 65521 = B) :
    TV b L f (packV A B) 4 a l rv ad la s2 n o := by
  unfold TV; refine goA 4 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (v5 b L f A B hA hB _ _ _ _ _ _ _ _ had ?_) rfl rfl
  show (s2 - 65521#64).toNat = B
  rw [toNat_sub64 s2 65521 (by omega) hs2]; omega

/-- `sum2 += adler; if (sum2 >= BASE)`: a VALUE branch. One subtraction is the residue because sum2 + adler < 2 · BASE. -/
theorem v3 (A B : Nat) (hA : A < 65521) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (had : ad.toNat = A) (hS : s2.toNat + A < 2 * 65521) (hB : (s2.toNat + A) % 65521 = B) :
    TV b L f (packV A B) 3 a l rv ad la s2 n o := by
  have hs : (s2 + ad).toNat = s2.toNat + A := by rw [toNat_add64 s2 ad (by omega)]; omega
  unfold TV; refine goA 3 rfl rfl rfl ?_; vrunV FatA_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hc' : 65521 ≤ (s2 + ad).toNat := of_decide_eq_true hc
    refine jA (v4 b L f A B (by omega) (by omega) _ _ _ _ _ _ _ _ had ?_ ?_) rfl rfl
    · show 65521 ≤ (s2 + ad).toNat; omega
    · show (s2 + ad).toNat - 65521 = B; omega
  · have hc' : ¬ 65521 ≤ (s2 + ad).toNat := of_decide_eq_false hc
    refine jA (v5 b L f A B (by omega) (by omega) _ _ _ _ _ _ _ _ had ?_) rfl rfl
    show (s2 + ad).toNat = B; omega

/-- `adler -= BASE`. -/
theorem v2 (A B : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (had1 : 65521 ≤ ad.toNat)
    (had2 : ad.toNat - 65521 = A) (hA : A < 65521) (hS : s2.toNat + A < 2 * 65521) (hB : (s2.toNat + A) % 65521 = B) :
    TV b L f (packV A B) 2 a l rv ad la s2 n o := by
  unfold TV; refine goA 2 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (v3 b L f A B hA _ _ _ _ _ _ _ _ ?_ hS hB) rfl rfl
  show (ad - 65521#64).toNat = A
  rw [toNat_sub64 ad 65521 (by omega) had1]; omega

/-- `adler += buf[0]; if (adler >= BASE)`: the one load, then a VALUE branch. -/
theorem v1 (A B : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (ho : 0 ≤ o) (hoL : o < L)
    (ha0 : ad.toNat < 65536) (hb0 : s2.toNat < 65521) (hA : (ad.toNat + byteN (f (b + o))) % 65521 = A)
    (hB : (s2.toNat + (ad.toNat + byteN (f (b + o)))) % 65521 = B) : TV b L f (packV A B) 1 a l rv ad la s2 n o := by
  have hd := byteN_lt (f (b + o))
  simp only [byteN] at hA hB hd
  have hz : (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + (o + 0))))).toNat =
      ad.toNat + (BitVec.ofInt 8 (f (b + o))).toNat := by rw [toNat_add_zext8 _ _ ha0, Int.add_zero]
  unfold TV; refine goA 1 rfl rfl rfl ?_; vrunV FatA_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hc' : 65521 ≤ (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + (o + 0))))).toNat := of_decide_eq_true hc
    refine jA (v2 b L f A B _ _ _ _ _ _ _ _ ?_ ?_ (by omega) (by omega) (by omega)) rfl rfl
    · show 65521 ≤ (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + (o + 0))))).toNat; omega
    · show (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + (o + 0))))).toNat - 65521 = A; omega
  · have hc' : ¬ 65521 ≤ (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + (o + 0))))).toNat := of_decide_eq_false hc
    refine jA (v3 b L f A B (by omega) _ _ _ _ _ _ _ _ ?_ (by omega) (by omega)) rfl rfl
    show (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + (o + 0))))).toNat = A; omega

/-- Block 0: the halves split by the masks, then `len == 1`; buf's offset is reset to 0. -/
theorem v0 (A B : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (hL1 : 1 ≤ L)
    (hl : l.toNat = 1) (hb0 : a.toNat / 65536 % 65536 < 65521) (hA : (a.toNat % 65536 + byteN (f b)) % 65521 = A)
    (hB : (a.toNat / 65536 % 65536 + (a.toNat % 65536 + byteN (f b))) % 65521 = B) :
    TV b L f (packV A B) 0 a l rv ad la s2 n o := by
  unfold TV; refine goA 0 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (v1 b L f A B _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_) rfl rfl
  · show (0 : Int) ≤ 0; omega
  · show (0 : Int) < L; omega
  · show (a &&& 65535#64).toNat < 65536
    rw [toNat_lo16]; omega
  · show ((a >>> 16) &&& 65535#64).toNat < 65521
    rw [toNat_hi16]; omega
  · show ((a &&& 65535#64).toNat + byteN (f (b + 0))) % 65521 = A
    rw [toNat_lo16, Int.add_zero]; omega
  · show (((a >>> 16) &&& 65535#64).toNat + ((a &&& 65535#64).toNat + byteN (f (b + 0)))) % 65521 = B
    rw [toNat_hi16, toNat_lo16, Int.add_zero]; omega

end

/-- adler32_z's VALUE at len = 1: for every running checksum whose high half b0 is below 65521 (a0 is free) and every cell
  contents f, from a region of at least one cell at buf, no run faults, and every finishing run returns the Adler-32 of buf[0]
  continued from adler (AdlerSpec's `adlerVal`, zlib's definition) and leaves the region unchanged. b0 < 65521 is sufficient,
  not exact (READ-534 F1). buf is NON-NULL: it holds a capability (T's ASSUMED NON-NULL, C2); the theorem says nothing at
  buf = Z_NULL. -/
theorem adler_value1 (adler b : Int) (L : Nat) (f : Int → Int) (hL : 1 ≤ L)
    (hb0 : (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521) :
    Triple (RegionAt b L f) (eAdler adler b 1)
      (PostV b L f (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b 1))) := by
  rw [eAdler_eq]
  vrunV FatA_subst
  refine jA (v0 b L f (adA (BitVec.ofInt 64 adler).toNat f b 1 % 65521) (adB (BitVec.ofInt 64 adler).toNat f b 1 % 65521)
    _ _ _ _ _ _ _ _ hL ?_ ?_ ?_ ?_) rfl rfl
  · show (BitVec.ofInt 64 1).toNat = 1
    rfl
  · show (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521
    omega
  · show ((BitVec.ofInt 64 adler).toNat % 65536 + byteN (f b)) % 65521 = adA (BitVec.ofInt 64 adler).toNat f b 1 % 65521
    rw [adA_one]
  · show ((BitVec.ofInt 64 adler).toNat / 65536 % 65536 + ((BitVec.ofInt 64 adler).toNat % 65536 + byteN (f b))) % 65521
      = adB (BitVec.ofInt 64 adler).toNat f b 1 % 65521
    rw [adB_one]

end Brownfield.MC

#print axioms Brownfield.MC.v3
#print axioms Brownfield.MC.adler_value1
