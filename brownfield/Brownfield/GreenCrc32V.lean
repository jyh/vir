/-
  STATUS-vir row 556 (PREDICTIONS-CRC32-VALUE CV1, CV5-CV6): zlib crc32_z_V1's VALUE at L2 over T's UNMODIFIED non-movechk term
  (TL_crc32_v1.lean), on the block stepper. GreenCrc32's block lemmas carried with values: at both loops the crc slot (crc.addr's)
  is `crcRun c0 fb b j`, buf's offset is j and j + len slot = len0 ≤ Lb. A table load is stepped by row 555's local step (ldR with
  and255) beside vstepV. A round is turned into the spec's byte step by `roundT` (CrcSpec's table and round lemmas, stated in the
  stepper's own syntax, read from the probe bf-186). The 8-round block has its own lemma, entered with a continuation. There is
  no value branch: every test is on len.
-/
import Brownfield.GreenCrc32
import Brownfield.StepperV
import Brownfield.CrcSpec

namespace Brownfield.CRV
open VIRC VIRL1 VIRL2
open Brownfield.CR (FatC FatC_subst sC goC goRC jC and255 bv eCrcV1 eCrcV1_eq)
open Brownfield.CRS

/-- The value postcondition: the result is R, and both regions are unchanged. -/
def PostCV (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64) : Atom₂ → Assn :=
  fun v σ => v = bv R ∧ (RegionAt b Lb fb ∗ RegionAt t 256 ft) σ

/-- The triple from block k's entry, with the result R. -/
def TCV (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatC (sC k c l rv ca la o b t)) (PostCV b t Lb fb ft R)

/-- The table region holds zlib's table (CV1's htab). -/
def TabZ (t : Int) (ft : Int → Int) : Prop := ∀ j : Nat, j < 256 → ft (t + j) = (zTab.getD j 0 : Int)

/-- The value stepper with row 555's table-load step. -/
macro "vstepCV" : tactic => `(tactic| first | vstepV | (refine ldR rfl (and255 _) ?_))
syntax "vrunCV " ident : tactic
macro_rules
  | `(tactic| vrunCV $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepCV; try vnorm $h))))

theorem byteB_lt (x : Int) : (byteB x).toNat < 256 := by
  unfold byteB
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  exact (BitVec.ofInt 8 x).isLt

theorem and255lt (x : BitVec 64) : (x &&& 255#64).toNat < 256 := by
  have h : (x &&& 255#64).toNat ≤ 255 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  omega

/-- A table cell read at a masked index, as T reads it, is crc8 of the index. -/
theorem tabT (t : Int) (ft : Int → Int) (htab : TabZ t ft) (i : BitVec 64) (hi : i.toNat < 256) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (ft (t + (0 + i.toInt)))) = crc8 i := by
  have hint : i.toInt = (i.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  rw [hint, Int.zero_add, htab i.toNat hi]
  exact tab_read i hi

/-- One round of T's loop body (bf-186's stepped form, at BitVec 64): register c, the byte cell x. A stepped round is restated
  as `rnd` by `show` (defeq, so the stepper's `Width.n` widths are seen through), then rewritten by `rnd_eq`. -/
def rnd (t : Int) (ft : Int → Int) (c : BitVec 64) (x : Int) : BitVec 64 :=
  (c >>> 8) ^^^ BitVec.setWidth 64 (BitVec.ofInt 32 (ft (t + (0 + ((c ^^^ byteB x) &&& 255#64).toInt))))

/-- A round of T's loop is the spec's byte step (CrcSpec's table and round lemmas). -/
theorem rnd_eq (t : Int) (ft : Int → Int) (htab : TabZ t ft) (c : BitVec 64) (x : Int) : rnd t ft c x = crc8 (c ^^^ byteB x) := by
  unfold rnd
  rw [tabT t ft htab _ (and255lt _)]
  exact round c (byteB x) (byteB_lt x)

/-- The spec's step, with the cell's offset and the register given by equations (so a stepped offset `o + 1 + … + 1` fits). -/
theorem crcRun_step (c : BitVec 64) (f : Int → Int) (p : Int) (n : Nat) (q : Int) (hq : q = p + n) (X : BitVec 64)
    (hX : X = crcRun c f p n) : crc8 (X ^^^ byteB (f q)) = crcRun c f p (n + 1) := by
  subst hq hX
  rfl

/-- T's `crc ^ -1` (block 2) is the C's `~crc`. -/
theorem notx (x : BitVec 64) : x ^^^ 18446744073709551615#64 = ~~~x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have m : (18446744073709551615#64).getLsbD i = decide (i < 64) := Nat.testBit_two_pow_sub_one 64 i
  rw [BitVec.getLsbD_xor, m, BitVec.getLsbD_not]
  simp [hi]

section
variable (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64)

theorem v9 (c l rv ca la : BitVec 64) (o : Int) (h : rv = R) : TCV b t Lb fb ft R 9 c l rv ca la o := by
  unfold TCV; refine goRC rfl rfl ?_; vnorm FatC_subst
  exact ret_rule' rfl (fun _ hσ => ⟨by subst h; rfl, hσ⟩)

/-- Block 8 (while.end71): retval := crc ^ 0xffffffff, then return. -/
theorem v8 (c l rv ca la : BitVec 64) (o : Int) (h : ca ^^^ 0xffffffff#64 = R) : TCV b t Lb fb ft R 8 c l rv ca la o := by
  unfold TCV; refine goC 8 rfl rfl rfl ?_; vrunCV FatC_subst
  refine jC (v9 b t Lb fb ft R _ _ _ _ _ _ ?_) rfl rfl
  show ca ^^^ 0xffffffff#64 = R
  exact h

/-- The tail `while (len)` (blocks 6, 7): one byte and one table entry a trip. -/
theorem v6 (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64) (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R)
    (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      ca = crcRun c0 fb b j → TCV b t Lb fb ft R 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o j hk hoj hinv hI
    obtain rfl : j = len := by omega
    unfold TCV; refine goC 6 rfl rfl rfl ?_; vrunCV FatC_subst
    refine jC (v8 b t Lb fb ft R _ _ _ _ _ _ ?_) rfl rfl
    rw [hI]
    exact hR
  | succ k ih =>
    intro ca la o j hk hoj hinv hI
    unfold TCV; refine goC 6 rfl rfl rfl ?_; vrunCV FatC_subst
    refine goC 7 rfl rfl rfl ?_; vrunCV FatC_subst
    refine jC (ih _ _ _ (j + 1) ?_ ?_ ?_ ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · omega
    · show j + 1 + (la + 18446744073709551615#64).toNat = len
      rw [toNat_dec64 la (by omega)]; omega
    · show rnd t ft _ _ = _
      rw [rnd_eq t ft htab, hI]
      exact crcRun_step c0 fb b j _ (by omega) _ rfl

/-- ONE trip of the unrolled `while (len >= 8)` (block 4): `len -= 8`, eight rounds at o … o+7, into block 3. -/
theorem v4 (htab : TabZ t ft) (c0 : BitVec 64) (c l rv ca la : BitVec 64) (o : Int) (j : Nat) (hoj : o = j)
    (h8 : 8 ≤ la.toNat) (hjL : j + la.toNat ≤ Lb) (hI : ca = crcRun c0 fb b j)
    (K : ∀ (ca' la' : BitVec 64) (o' : Int), o' = ((j + 8 : Nat) : Int) → la'.toNat = la.toNat - 8 →
      ca' = crcRun c0 fb b (j + 8) → TCV b t Lb fb ft R 3 c l rv ca' la' o') :
    TCV b t Lb fb ft R 4 c l rv ca la o := by
  unfold TCV; refine goC 4 rfl rfl rfl ?_; vrunCV FatC_subst
  refine jC (K _ _ _ ?_ ?_ ?_) rfl rfl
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

/-- The unrolled loop (block 3), by strong induction on len's slot: 8 bytes a trip (v4), exit through block 5 to the tail. -/
theorem v3 (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64) (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R)
    (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      ca = crcRun c0 fb b j → TCV b t Lb fb ft R 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o j hk hoj hinv hI
    unfold TCV; refine goC 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · have K : ∀ (ca' la' : BitVec 64) (o' : Int), o' = ((j + 8 : Nat) : Int) → la'.toNat = la.toNat - 8 →
          ca' = crcRun c0 fb b (j + 8) → TCV b t Lb fb ft R 3 c l rv ca' la' o' :=
        fun ca' la' o' ho' hla' hI' => ih la'.toNat (by omega) ca' la' o' (j + 8) rfl ho' (by omega) hI'
      vrunCV FatC_subst
      exact jC (v4 b t Lb fb ft R htab c0 _ _ _ _ _ _ j hoj h8 (by omega) hI K) rfl rfl
    · vrunCV FatC_subst
      refine goC 5 rfl rfl rfl ?_; vrunCV FatC_subst
      exact jC (v6 b t Lb fb ft R htab len hL c0 hR _ _ _ _ _ _ _ j rfl hoj hinv hI) rfl rfl

/-- Block 0 (the folded null test: buf is a capability), block 2's pre-conditioning, then the unrolled loop at j = 0. -/
theorem v0 (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64)
    (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R) (c l rv ca la : BitVec 64) (o : Int) (hl : l.toNat = len)
    (hc0 : ~~~c &&& 0xffffffff#64 = c0) : TCV b t Lb fb ft R 0 c l rv ca la o := by
  unfold TCV; refine goC 0 rfl rfl rfl ?_; vrunCV FatC_subst
  refine goC 2 rfl rfl rfl ?_; vrunCV FatC_subst
  refine jC (v3 b t Lb fb ft R htab len hL c0 hR _ _ _ _ _ _ _ 0 rfl ?_ ?_ ?_) rfl rfl
  · omega
  · omega
  · show (c ^^^ 18446744073709551615#64) &&& 4294967295#64 = c0
    rw [notx]
    exact hc0

end

/-- CV1: crc32_z_V1 (zlib's crc32_z without W, the table a parameter) computes CRC-32 at L2 over T's term. From buf's region (at
  least len's size_t reading of cells) and the table's (256 cells holding zlib's crc_table), no run faults, every finishing run
  returns `crc32Val crc fb b len` (CrcSpec: the bitwise CRC-32 of buf[0, len) continuing from crc), and both regions are
  unchanged. No hypothesis on buf's cells or on crc. buf is NON-NULL: it holds a capability (T's ASSUMED NON-NULL, C2). -/
theorem crc32_v1_value (crc len b t : Int) (Lb : Nat) (fb ft : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (htab : ∀ j : Nat, j < 256 → ft (t + j) = (zTab.getD j 0 : Int)) :
    Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (eCrcV1 crc b len t)
      (PostCV b t Lb fb ft (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) := by
  rw [eCrcV1_eq]
  vrunCV FatC_subst
  exact jC (v0 b t Lb fb ft _ htab ((BitVec.ofInt 64 len).toNat) hlen (~~~(BitVec.ofInt 64 crc) &&& 0xffffffff#64) rfl
    _ _ _ _ _ _ (by rfl) (by rfl)) rfl rfl

end Brownfield.CRV

#print axioms Brownfield.CRV.rnd_eq
#print axioms Brownfield.CRV.v4
#print axioms Brownfield.CRV.v3
#print axioms Brownfield.CRV.crc32_v1_value
