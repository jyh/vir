/-
  STATUS-vir row 561 CM2 (PREDICTIONS-CRC32-MC CM2): zlib's ORIGINAL crc32_z computes CRC-32 at L2 over T's PROBED term
  (TL_crc32_mcj.lean, --movechk-join, row 558), with row 557's crc32_value statement: hlen, and hinit against the term's own
  emitted initializer (C3). GreenCrc32V's block lemmas over FatM, stepped by vstepV beside row 555's table load and row 561's
  probe rule letP with its `ret 0`. The probes change no value, so the invariants are row 556's.
-/
import Brownfield.GreenCrc32MC
import Brownfield.GreenCrc32Orig

namespace Brownfield.CMV
open VIRC VIRL1 VIRL2
open Brownfield.CR (sC and255)
open Brownfield.CM (FatM FatM_subst goM goRM jM letP eCrcM eCrcM_eq)
open Brownfield.CRV (PostCV TabZ rnd rnd_eq crcRun_step notx)
open Brownfield.CRS

/-- The triple from block k's entry of the probed term, with the result R. -/
def TMV (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatM (sC k c l rv ca la o b t)) (PostCV b t Lb fb ft R)

/-- The value stepper over the probed term: vstepV, the table load, the probe's letE (letP) and its `ret 0`. -/
macro "vstepMV" : tactic => `(tactic| first
  | vstepV
  | (refine ldR rfl (and255 _) ?_)
  | (refine letP ?_ (fun _ => ?_))
  | (exact ret_rule' rfl (fun _ h => h)))
syntax "vrunMV " ident : tactic
macro_rules
  | `(tactic| vrunMV $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepMV; try vnorm $h))))

section
variable (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64)

theorem w9 (c l rv ca la : BitVec 64) (o : Int) (h : rv = R) : TMV b t Lb fb ft R 9 c l rv ca la o := by
  unfold TMV; refine goRM rfl rfl ?_; vnorm FatM_subst
  exact ret_rule' rfl (fun _ hσ => ⟨by subst h; rfl, hσ⟩)

/-- Block 8: retval := crc ^ 0xffffffff, then return. -/
theorem w8 (c l rv ca la : BitVec 64) (o : Int) (h : ca ^^^ 0xffffffff#64 = R) : TMV b t Lb fb ft R 8 c l rv ca la o := by
  unfold TMV; refine goM 8 rfl rfl rfl ?_; vrunMV FatM_subst
  refine jM (w9 b t Lb fb ft R _ _ _ _ _ _ ?_) rfl rfl
  show ca ^^^ 0xffffffff#64 = R
  exact h

/-- The tail `while (len)` (blocks 6, 7): one byte, one probe and one table entry a trip. -/
theorem w6 (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64) (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R)
    (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      ca = crcRun c0 fb b j → TMV b t Lb fb ft R 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o j hk hoj hinv hI
    obtain rfl : j = len := by omega
    unfold TMV; refine goM 6 rfl rfl rfl ?_; vrunMV FatM_subst
    refine jM (w8 b t Lb fb ft R _ _ _ _ _ _ ?_) rfl rfl
    rw [hI]
    exact hR
  | succ k ih =>
    intro ca la o j hk hoj hinv hI
    unfold TMV; refine goM 6 rfl rfl rfl ?_; vrunMV FatM_subst
    refine goM 7 rfl rfl rfl ?_; vrunMV FatM_subst
    refine jM (ih _ _ _ (j + 1) ?_ ?_ ?_ ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · omega
    · show j + 1 + (la + 18446744073709551615#64).toNat = len
      rw [toNat_dec64 la (by omega)]; omega
    · show rnd t ft _ _ = _
      rw [rnd_eq t ft htab, hI]
      exact crcRun_step c0 fb b j _ (by omega) _ rfl

/-- ONE trip of the unrolled block (block 4): `len -= 8`, eight rounds with eight probes at o … o+7, into block 3. -/
theorem w4 (htab : TabZ t ft) (c0 : BitVec 64) (c l rv ca la : BitVec 64) (o : Int) (j : Nat) (hoj : o = j)
    (h8 : 8 ≤ la.toNat) (hjL : j + la.toNat ≤ Lb) (hI : ca = crcRun c0 fb b j)
    (K : ∀ (ca' la' : BitVec 64) (o' : Int), o' = ((j + 8 : Nat) : Int) → la'.toNat = la.toNat - 8 →
      ca' = crcRun c0 fb b (j + 8) → TMV b t Lb fb ft R 3 c l rv ca' la' o') :
    TMV b t Lb fb ft R 4 c l rv ca la o := by
  unfold TMV; refine goM 4 rfl rfl rfl ?_; vrunMV FatM_subst
  refine jM (K _ _ _ ?_ ?_ ?_) rfl rfl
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

/-- The unrolled loop (block 3), by strong induction on len's slot: 8 bytes a trip (w4), exit through block 5 to the tail. -/
theorem w3 (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64) (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R)
    (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      ca = crcRun c0 fb b j → TMV b t Lb fb ft R 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o j hk hoj hinv hI
    unfold TMV; refine goM 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · have K : ∀ (ca' la' : BitVec 64) (o' : Int), o' = ((j + 8 : Nat) : Int) → la'.toNat = la.toNat - 8 →
          ca' = crcRun c0 fb b (j + 8) → TMV b t Lb fb ft R 3 c l rv ca' la' o' :=
        fun ca' la' o' ho' hla' hI' => ih la'.toNat (by omega) ca' la' o' (j + 8) rfl ho' (by omega) hI'
      vrunMV FatM_subst
      exact jM (w4 b t Lb fb ft R htab c0 _ _ _ _ _ _ j hoj h8 (by omega) hI K) rfl rfl
    · vrunMV FatM_subst
      refine goM 5 rfl rfl rfl ?_; vrunMV FatM_subst
      exact jM (w6 b t Lb fb ft R htab len hL c0 hR _ _ _ _ _ _ _ j rfl hoj hinv hI) rfl rfl

/-- Block 0 (the folded null test), block 2's pre-conditioning, then the unrolled loop at j = 0. -/
theorem w0 (htab : TabZ t ft) (len : Nat) (hL : len ≤ Lb) (c0 : BitVec 64)
    (hR : crcRun c0 fb b len ^^^ 0xffffffff#64 = R) (c l rv ca la : BitVec 64) (o : Int) (hl : l.toNat = len)
    (hc0 : ~~~c &&& 0xffffffff#64 = c0) : TMV b t Lb fb ft R 0 c l rv ca la o := by
  unfold TMV; refine goM 0 rfl rfl rfl ?_; vrunMV FatM_subst
  refine goM 2 rfl rfl rfl ?_; vrunMV FatM_subst
  refine jM (w3 b t Lb fb ft R htab len hL c0 hR _ _ _ _ _ _ _ 0 rfl ?_ ?_ ?_) rfl rfl
  · omega
  · omega
  · show (c ^^^ 18446744073709551615#64) &&& 4294967295#64 = c0
    rw [notx]
    exact hc0

end

/-- The probed term's emitted initializer is row 557's, cell for cell (both are T's rendering of crc32.h's table). -/
theorem mcj_init_eq : tl_crc32_mcj_crc_table_init = tl_crc32_crc_table_init := rfl

/-- CM2: when the global's region holds the probed term's emitted initializer (its C3 assumption), the original crc32_z over
  T's PROBED term computes the bitwise CRC-32 of buf[0, len) continuing from crc, and both regions are unchanged. Row 557's
  crc32_value statement, over eCrcM. -/
theorem crc32_mcj_value (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_mcj_crc_table_init.getD j 0) :
    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCrcM crc b len g)
      (PostCV b g Lb fb fg (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) := by
  have htab : TabZ g fg := fun j hj => by
    rw [hinit j hj, mcj_init_eq]
    exact CRO.init_get ⟨j, hj⟩
  rw [eCrcM_eq]
  vrunMV FatM_subst
  exact jM (w0 b g Lb fb fg _ htab ((BitVec.ofInt 64 len).toNat) hlen (~~~(BitVec.ofInt 64 crc) &&& 0xffffffff#64) rfl
    _ _ _ _ _ _ (by rfl) (by rfl)) rfl rfl

end Brownfield.CMV

#print axioms Brownfield.CMV.w4
#print axioms Brownfield.CMV.crc32_mcj_value
