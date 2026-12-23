/-
  STATUS-vir row 750 stage 0b (PREDICTIONS-HARDENED-CJ-0 HE3): GreenCrc32Cv.lean under asserted renames (CVS → CVSJ, CVV → CVVJ,
  Cv → Cvj, cv → cvj), then by hand (tools/mk_crc32_cvj.py): `vrunCJ` for `vrunC`, so T's `--poison-join` statements are
  stepped with no hand step; the BYTE premise `hbyte` on v6, v4body, v3, v0 and the claim, passed at every call; the byte facts at each read's address in context before the
  stepper reaches it. Block 4's trip, inline in the
  plain v3, is its own lemma v4body (DESIGN-CRC32-HARDENED (R)). The plain text follows.
  STATUS-vir row 565 (PREDICTIONS-CRC32-CV CC1–CC4): zlib's original crc32_z memory-safe at L2 over T's `--cap-var` term
  (TL_crc32_cv.lean, row 564), CLOSED: Γ₀ = [CAP_crc_table, CAP_buf] (index 0 first) substituted by the two caps. Every memory op's
  cap operand is a variable bound first by an inserted `letE (ret <projection>)`, and the stepper takes each by `letRet_rule` (vstep's
  first alternative). So this is GreenCrc32's proof (row 555), re-targeted at FatCvj with its own stepper (`vrunC`), state (`sC`) and
  mask bound (`and255`): no new rule, no library line. Row 557's statement (hlen alone, value-free) over the closed instance.
-/
import Brownfield.GreenCrc32
import Brownfield.TL_crc32_cvj
import Brownfield.S2B.StepJC

namespace Brownfield.CVSJ
open VIRC VIRL1 VIRL2
open Brownfield.CR (sC PostC cRet)

def DlCvj : Tm₂ := raiseT tl_crc32_cvj_body
def FatCvj : Atom₂ := .fix tunit tunit DlCvj

/-- T's cap-var dispatcher for crc32_z is a `chain` of 9 tested blocks and a default (kernel-checked, every tag). -/
theorem cvj_chain : tl_crc32_cvj_body = chain 0 (splitN 64 tl_crc32_cvj_body).1 (splitN 64 tl_crc32_cvj_body).2 := rfl
example : (splitN 64 tl_crc32_cvj_body).1.length = 9 := rfl

/-- Block 9, `return`, is the chain's default, and it is V1's `cRet` (it holds no memory op, so `--cap-var` inserts nothing). -/
theorem cvj_default : (splitN 64 tl_crc32_cvj_body).2 = cRet := rfl

theorem FatCvj_subst (k : Nat) (v : Atom₂) : Atom.subst FatCvj k v = FatCvj :=
  Atom.subst_wfB FatCvj v (n := 0) rfl (Nat.zero_le k)

/-- The triple from block k's entry: the state is V1's (`sC`), with the caps in the same two slots. -/
def TCvj (b t : Int) (Lb : Nat) (fb ft : Int → Int) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatCvj (sC k c l rv ca la o b t)) (PostC b t Lb fb ft)

theorem goCvj {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatCvj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_crc32_cvj_body).1[k]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatCvj) Q) : Triple P (.app FatCvj a) Q :=
  enter k cvj_chain ha hv hb h

theorem goRCvj {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatCvj)) = some (.const (.int 9)))
    (h : Triple P (((raiseT cRet).subst 0 v).subst 0 FatCvj) Q) : Triple P (.app FatCvj a) Q := by
  rw [← cvj_default] at h
  exact enter_default 9 cvj_chain ha hv rfl h

theorem jCvj {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatCvj a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatCvj a) Q :=
  jump_congr h ha ha'

section
variable (b t : Int) (Lb : Nat) (fb ft : Int → Int)

theorem v9 (c l rv ca la : BitVec 64) (o : Int) : TCvj b t Lb fb ft 9 c l rv ca la o := by
  unfold TCvj; refine goRCvj rfl rfl ?_; vnorm FatCvj_subst
  exact ret_rule' rfl (fun _ h => h)

theorem v8 (c l rv ca la : BitVec 64) (o : Int) : TCvj b t Lb fb ft 8 c l rv ca la o := by
  unfold TCvj; refine goCvj 8 rfl rfl rfl ?_; vrunCJ FatCvj_subst
  exact jCvj (v9 b t Lb fb ft _ _ _ _ _ _) rfl rfl

/-- The tail `while (len)` (blocks 6, 7): o + la = len0. -/
theorem v6 (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TCvj b t Lb fb ft 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o hk ho hinv
    unfold TCvj; refine goCvj 6 rfl rfl rfl ?_; vrunCJ FatCvj_subst
    exact jCvj (v8 b t Lb fb ft _ _ _ _ _ _) rfl rfl
  | succ k ih =>
    intro ca la o hk ho hinv
    -- row 750: block 7 reads buf[o + 0]
    have hbo : 0 ≤ fb (b + o) ∧ fb (b + o) ≤ 255 := hbyte o (by omega) (by omega)
    unfold TCvj; refine goCvj 6 rfl rfl rfl ?_; vrunCJ FatCvj_subst
    refine goCvj 7 rfl rfl rfl ?_; vrunCJ FatCvj_subst
    refine jCvj (ih _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show _ + ((la + 18446744073709551615#64).toNat : Int) = len
      rw [toNat_dec64 la (by omega)]; omega

-- row 750 (A): a disclosed budget, measured need 203,270 (bf-637)
set_option maxHeartbeats 400000 in
/-- ONE trip of the unrolled loop (block 4: `len -= 8`, eight rounds at o … o+7), into block 3 at o + 8. Its own declaration
  (row 750, DESIGN-CRC32-HARDENED (R)): the plain v3 stepped this trip inline; hardened, it carries 8 statements more. -/
theorem v4body (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (c l rv ca la : BitVec 64) (o : Int) (ho : 0 ≤ o) (hoL : o + 8 ≤ Lb)
    (H3 : ∀ (ca' : BitVec 64) (o' : Int), o' = o + 8 → TCvj b t Lb fb ft 3 c l rv ca' (la - 8#64) o') :
    TCvj b t Lb fb ft 4 c l rv ca la o := by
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
  unfold TCvj; refine goCvj 4 rfl rfl rfl ?_; vrunCJ FatCvj_subst
  refine jCvj (H3 _ _ ?_) rfl rfl
  omega

/-- The unrolled `while (len >= 8)` (blocks 3, 4, the trip by v4body; exit 5 → 6): o + la = len0. -/
theorem v3 (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TCvj b t Lb fb ft 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o hk ho hinv
    unfold TCvj; refine goCvj 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · vrunCJ FatCvj_subst
      refine jCvj (v4body b t Lb fb ft hbyte c l rv ca la o ho (by omega) (fun _ o' ho' => ?_)) rfl rfl
      subst ho'
      refine ih _ ?_ _ _ _ rfl (by omega) ?_
      · show (la - 8#64).toNat < k
        rw [toNat_sub64 la 8 (by omega) h8]; omega
      · show _ + ((la - 8#64).toNat : Int) = len
        rw [toNat_sub64 la 8 (by omega) h8]; omega
    · vrunCJ FatCvj_subst
      refine goCvj 5 rfl rfl rfl ?_; vrunCJ FatCvj_subst
      exact jCvj (v6 b t Lb fb ft hbyte len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

/-- Block 0 (the folded null test), then block 2's pre-conditioning, then the unrolled loop at o = 0. -/
theorem v0 (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (len : Int) (hL : len ≤ Lb) (c l rv ca la : BitVec 64) (o : Int) (hl : (l.toNat : Int) = len) :
    TCvj b t Lb fb ft 0 c l rv ca la o := by
  unfold TCvj; refine goCvj 0 rfl rfl rfl ?_; vrunCJ FatCvj_subst
  refine goCvj 2 rfl rfl rfl ?_; vrunCJ FatCvj_subst
  exact jCvj (v3 b t Lb fb ft hbyte len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

end

/-- The lifted cap-var program, OPEN over Γ₀ = [CAP_crc_table, CAP_buf] (index 0 first). -/
def eCvj (crc len : Int) : Tm₂ := raiseT (tl_crc32_cvj crc len)

/-- Its CLOSED instance: Γ₀ index 0 (the table) by g, then index 1 (buf, now index 0) by b. -/
def eCvj' (crc b len g : Int) : Tm₂ := ((eCvj crc len).subst 0 (.const (.cap g) : Atom₂)).subst 0 (.const (.cap b) : Atom₂)

set_option maxRecDepth 200000 in
/-- CC1: the closed instance folds to the entry with the dispatcher's fix atom as `FatCvj` and the caps in the state's two slots
  (spliced by tools/splice_entry_cv.py, the substitution-aware copy of splice_entry.py, never typed). -/
theorem eCvj'_eq (crc b len g : Int) : eCvj' crc b len g =
    .letOp (.m (.ofInt .w64)) [(.const (.int crc))] tunit (.letOp (.m (.ofInt .w64)) [(.const (.int len))] tunit (.app FatCvj (.pair (.const (.int 0)) (.pair (.var 1) (.pair (.var 0) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.cap b)) (.pair (.const (.cap g)) (.const (.int 0))))))))))))) := rfl

/-- Row 750 (HE3): the HARDENED crc32_z (T's `--cap-var --poison-join` term: a read of a buf cell that is not a byte
  FAULTS): the plain claim plus `hbyte`, every cell of buf's region a byte. The plain:
  CC2: zlib's original crc32_z is memory-safe at L2 over T's `--cap-var` term, closed by the buffer's and the table's caps: row
  557's `crc32_safe` statement (hlen alone, no hypothesis on any cell's value) over `eCvj'`. -/
theorem crc32_cvj_safe (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int)
    (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) :
    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCvj' crc b len g) (PostC b g Lb fb fg) := by
  rw [eCvj'_eq]
  vrunCJ FatCvj_subst
  exact jCvj (v0 b g Lb fb fg hbyte ((BitVec.ofInt 64 len).toNat) (by omega) _ _ _ _ _ _ (by rfl)) rfl rfl

end Brownfield.CVSJ

#print axioms Brownfield.CVSJ.eCvj'_eq
#print axioms Brownfield.CVSJ.v3
#print axioms Brownfield.CVSJ.v4body
#print axioms Brownfield.CVSJ.crc32_cvj_safe
