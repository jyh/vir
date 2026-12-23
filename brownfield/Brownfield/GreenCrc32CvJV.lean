/-
  STATUS-vir row 750 stage 0c (PREDICTIONS-HARDENED-CJ-0 HE4): GreenCrc32CvV.lean under asserted renames (CVS → CVSJ, CVV → CVVJ,
  Cv → Cvj, cv → cvj), then by hand (tools/mk_crc32_cvj.py): `vrunCVJ` for `vrunCV`, so T's `--poison-join` statements are
  stepped with no hand step; the BYTE premise `hbyte` on u6, u4, u3, u0 and the claim, passed at every call; the byte facts at each read's address in context before the
  stepper reaches it. The plain text follows.
  STATUS-vir row 567 (PREDICTIONS-CRC32-CV-VALUE CW1–CW3): zlib's original crc32_z computes CRC-32 at L2 over T's `--cap-var`
  term, closed (row 565's `eCvj'`), with row 557's crc32_value statement: hlen, and hinit against the term's own emitted initializer
  (T's C3). GreenCrc32V's block lemmas over FatCvj, with its stepper `vrunCV` (vstepV's `letRet_rule` takes each inserted letE). The
  section below is GreenCrc32V's, written by tools/mk_crc32cv_value.py under five renames (v → u for the lemma names), never by hand.
-/
import Brownfield.GreenCrc32CvJ
import Brownfield.GreenCrc32Orig

namespace Brownfield.CVVJ
open VIRC VIRL1 VIRL2
open Brownfield.CR (sC and255)
open Brownfield.CVSJ (FatCvj FatCvj_subst goCvj goRCvj jCvj eCvj' eCvj'_eq)
open Brownfield.CRV (PostCV TabZ rnd rnd_eq crcRun_step notx)
open Brownfield.CRS

/-- The triple from block k's entry of the closed cap-var term, with the result R. -/
def TCVv (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatCvj (sC k c l rv ca la o b t)) (PostCV b t Lb fb ft R)

section
variable (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64)

theorem u9 (c l rv ca la : BitVec 64) (o : Int) (h : rv = R) : TCVv b t Lb fb ft R 9 c l rv ca la o := by
  unfold TCVv; refine goRCvj rfl rfl ?_; vnorm FatCvj_subst
  exact ret_rule' rfl (fun _ hσ => ⟨by subst h; rfl, hσ⟩)

/-- Block 8 (while.end71): retval := crc ^ 0xffffffff, then return. -/
theorem u8 (c l rv ca la : BitVec 64) (o : Int) (h : ca ^^^ 0xffffffff#64 = R) : TCVv b t Lb fb ft R 8 c l rv ca la o := by
  unfold TCVv; refine goCvj 8 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
  refine jCvj (u9 b t Lb fb ft R _ _ _ _ _ _ ?_) rfl rfl
  show ca ^^^ 0xffffffff#64 = R
  exact h

/-- The tail `while (len)` (blocks 6, 7): one byte and one table entry a trip. -/
theorem u6 (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64) (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R)
    (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      ca = crcRun c0 fb b j → TCVv b t Lb fb ft R 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o j hk hoj hinv hI
    obtain rfl : j = len := by omega
    unfold TCVv; refine goCvj 6 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
    refine jCvj (u8 b t Lb fb ft R _ _ _ _ _ _ ?_) rfl rfl
    rw [hI]
    exact hR
  | succ k ih =>
    intro ca la o j hk hoj hinv hI
    -- row 750: block 7 reads buf[o + 0]
    have hbo : 0 ≤ fb (b + o) ∧ fb (b + o) ≤ 255 := hbyte o (by omega) (by omega)
    unfold TCVv; refine goCvj 6 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
    refine goCvj 7 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
    refine jCvj (ih _ _ _ (j + 1) ?_ ?_ ?_ ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · omega
    · show j + 1 + (la + 18446744073709551615#64).toNat = len
      rw [toNat_dec64 la (by omega)]; omega
    · show rnd t ft _ _ = _
      rw [rnd_eq t ft htab, hI]
      exact crcRun_step c0 fb b j _ (by omega) _ rfl

-- row 750 (A): a disclosed budget, measured need 210,738 (bf-637)
set_option maxHeartbeats 400000 in
/-- ONE trip of the unrolled `while (len >= 8)` (block 4): `len -= 8`, eight rounds at o … o+7, into block 3. -/
theorem u4 (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (htab : TabZ t ft) (c0 : BitVec 64) (c l rv ca la : BitVec 64) (o : Int) (j : Nat) (hoj : o = j)
    (h8 : 8 ≤ la.toNat) (hjL : j + la.toNat ≤ Lb) (hI : ca = crcRun c0 fb b j)
    (K : ∀ (ca' la' : BitVec 64) (o' : Int), o' = ((j + 8 : Nat) : Int) → la'.toNat = la.toNat - 8 →
      ca' = crcRun c0 fb b (j + 8) → TCVv b t Lb fb ft R 3 c l rv ca' la' o') :
    TCVv b t Lb fb ft R 4 c l rv ca la o := by
  -- row 750: block 4 reads buf[o + 0] … buf[o + 7]
  have hbo : 0 ≤ fb (b + o) ∧ fb (b + o) ≤ 255 := hbyte o (by omega) (by omega)
  have hb1 : 0 ≤ fb (b + (o + 1)) ∧ fb (b + (o + 1)) ≤ 255 := hbyte (o + 1) (by omega) (by omega)
  have hb2n : 0 ≤ fb (b + (o + 1 + 1)) ∧ fb (b + (o + 1 + 1)) ≤ 255 := hbyte (o + 1 + 1) (by omega) (by omega)
  have hb2 : 0 ≤ fb (b + (o + 2)) ∧ fb (b + (o + 2)) ≤ 255 := hbyte (o + 2) (by omega) (by omega)
  have hb3n : 0 ≤ fb (b + (o + 1 + 1 + 1)) ∧ fb (b + (o + 1 + 1 + 1)) ≤ 255 := hbyte (o + 1 + 1 + 1) (by omega) (by omega)
  have hb3 : 0 ≤ fb (b + (o + 3)) ∧ fb (b + (o + 3)) ≤ 255 := hbyte (o + 3) (by omega) (by omega)
  have hb4n : 0 ≤ fb (b + (o + 1 + 1 + 1 + 1)) ∧ fb (b + (o + 1 + 1 + 1 + 1)) ≤ 255 := hbyte (o + 1 + 1 + 1 + 1) (by omega) (by omega)
  have hb4 : 0 ≤ fb (b + (o + 4)) ∧ fb (b + (o + 4)) ≤ 255 := hbyte (o + 4) (by omega) (by omega)
  have hb5n : 0 ≤ fb (b + (o + 1 + 1 + 1 + 1 + 1)) ∧ fb (b + (o + 1 + 1 + 1 + 1 + 1)) ≤ 255 := hbyte (o + 1 + 1 + 1 + 1 + 1) (by omega) (by omega)
  have hb5 : 0 ≤ fb (b + (o + 5)) ∧ fb (b + (o + 5)) ≤ 255 := hbyte (o + 5) (by omega) (by omega)
  have hb6n : 0 ≤ fb (b + (o + 1 + 1 + 1 + 1 + 1 + 1)) ∧ fb (b + (o + 1 + 1 + 1 + 1 + 1 + 1)) ≤ 255 := hbyte (o + 1 + 1 + 1 + 1 + 1 + 1) (by omega) (by omega)
  have hb6 : 0 ≤ fb (b + (o + 6)) ∧ fb (b + (o + 6)) ≤ 255 := hbyte (o + 6) (by omega) (by omega)
  have hb7n : 0 ≤ fb (b + (o + 1 + 1 + 1 + 1 + 1 + 1 + 1)) ∧ fb (b + (o + 1 + 1 + 1 + 1 + 1 + 1 + 1)) ≤ 255 := hbyte (o + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega) (by omega)
  have hb7 : 0 ≤ fb (b + (o + 7)) ∧ fb (b + (o + 7)) ≤ 255 := hbyte (o + 7) (by omega) (by omega)
  unfold TCVv; refine goCvj 4 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
  refine jCvj (K _ _ _ ?_ ?_ ?_) rfl rfl
  · omega
  · show (la - 8#64).toNat = la.toNat - 8
    exact toNat_sub64 la 8 (by omega) h8
  · show rnd t ft (rnd t ft (rnd t ft (rnd t ft (rnd t ft (rnd t ft (rnd t ft (rnd t ft _ _) _) _) _) _) _) _) _ = _
    repeat rw [rnd_eq t ft htab]
    rw [hI]
    exact crcRun_step c0 fb b (j + 7) _ (by omega) _ (crcRun_step c0 fb b (j + 6) _ (by omega) _
      (crcRun_step c0 fb b (j + 5) _ (by omega) _ (crcRun_step c0 fb b (j + 4) _ (by omega) _
      (crcRun_step c0 fb b (j + 3) _ (by omega) _ (crcRun_step c0 fb b (j + 2) _ (by omega) _
      (crcRun_step c0 fb b (j + 1) _ (by omega) _ (crcRun_step c0 fb b j _ (by omega) _ rfl)))))))

/-- The unrolled loop (block 3), by strong induction on len's slot: 8 bytes a trip (u4), exit through block 5 to the tail. -/
theorem u3 (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64) (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R)
    (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      ca = crcRun c0 fb b j → TCVv b t Lb fb ft R 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o j hk hoj hinv hI
    unfold TCVv; refine goCvj 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · have K : ∀ (ca' la' : BitVec 64) (o' : Int), o' = ((j + 8 : Nat) : Int) → la'.toNat = la.toNat - 8 →
          ca' = crcRun c0 fb b (j + 8) → TCVv b t Lb fb ft R 3 c l rv ca' la' o' :=
        fun ca' la' o' ho' hla' hI' => ih la'.toNat (by omega) ca' la' o' (j + 8) rfl ho' (by omega) hI'
      vrunCVJ FatCvj_subst
      exact jCvj (u4 b t Lb fb ft R hbyte htab c0 _ _ _ _ _ _ j hoj h8 (by omega) hI K) rfl rfl
    · vrunCVJ FatCvj_subst
      refine goCvj 5 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
      exact jCvj (u6 b t Lb fb ft R hbyte htab len hL c0 hR _ _ _ _ _ _ _ j rfl hoj hinv hI) rfl rfl

/-- Block 0 (the folded null test: buf is a capability), block 2's pre-conditioning, then the unrolled loop at j = 0. -/
theorem u0 (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64)
    (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R) (c l rv ca la : BitVec 64) (o : Int) (hl : l.toNat = len)
    (hc0 : ~~~c &&& 0xffffffff#64 = c0) : TCVv b t Lb fb ft R 0 c l rv ca la o := by
  unfold TCVv; refine goCvj 0 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
  refine goCvj 2 rfl rfl rfl ?_; vrunCVJ FatCvj_subst
  refine jCvj (u3 b t Lb fb ft R hbyte htab len hL c0 hR _ _ _ _ _ _ _ 0 rfl ?_ ?_ ?_) rfl rfl
  · omega
  · omega
  · show (c ^^^ 18446744073709551615#64) &&& 4294967295#64 = c0
    rw [notx]
    exact hc0

end

/-- CW1: the cap-var term's emitted initializer is row 557's, cell for cell. -/
theorem cvj_init_eq : tl_crc32_cvj_crc_table_init = tl_crc32_crc_table_init := rfl

/-- Row 750 (HE4): the HARDENED crc32_z (T's `--cap-var --poison-join` term: a read of a buf cell that is not a byte
  FAULTS): the plain claim plus `hbyte`, every cell of buf's region a byte. The plain:
  CW2: when the table's region holds the cap-var term's emitted initializer (its C3 assumption), zlib's original crc32_z over
  T's `--cap-var` term, closed by the two caps, computes the bitwise CRC-32 of buf[0, len) continuing from crc, and both regions
  are unchanged. Row 557's crc32_value statement, over `eCvj'`. -/
theorem crc32_cvj_value (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int)
    (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cvj_crc_table_init.getD j 0) :
    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCvj' crc b len g)
      (PostCV b g Lb fb fg (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) := by
  have htab : TabZ g fg := fun j hj => by
    rw [hinit j hj, cvj_init_eq]
    exact CRO.init_get ⟨j, hj⟩
  rw [eCvj'_eq]
  vrunCVJ FatCvj_subst
  exact jCvj (u0 b g Lb fb fg _ hbyte htab ((BitVec.ofInt 64 len).toNat) hlen (~~~(BitVec.ofInt 64 crc) &&& 0xffffffff#64) rfl
    _ _ _ _ _ _ (by rfl) (by rfl)) rfl rfl

end Brownfield.CVVJ

#print axioms Brownfield.CVVJ.cvj_init_eq
#print axioms Brownfield.CVVJ.u4
#print axioms Brownfield.CVVJ.crc32_cvj_value
