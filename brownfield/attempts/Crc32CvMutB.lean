/-
  STATUS-vir row 565 (PREDICTIONS-CRC32-CV CC1–CC4): zlib's original crc32_z memory-safe at L2 over T's `--cap-var` term
  (TL_crc32_cv.lean, row 564), CLOSED: Γ₀ = [CAP_crc_table, CAP_buf] (index 0 first) substituted by the two caps. Every memory op's
  cap operand is a variable bound first by an inserted `letE (ret <projection>)`, and the stepper takes each by `letRet_rule` (vstep's
  first alternative). So this is GreenCrc32's proof (row 555), re-targeted at FatCv with its own stepper (`vrunC`), state (`sC`) and
  mask bound (`and255`): no new rule, no library line. Row 557's statement (hlen alone, value-free) over the closed instance.
-/
import Brownfield.GreenCrc32
import Brownfield.TL_crc32_cv

namespace Brownfield.CVSB
open VIRC VIRL1 VIRL2
open Brownfield.CR (sC PostC cRet)

def DlCv : Tm₂ := raiseT tl_crc32_cv_body
def FatCv : Atom₂ := .fix tunit tunit DlCv

/-- T's cap-var dispatcher for crc32_z is a `chain` of 9 tested blocks and a default (kernel-checked, every tag). -/
theorem cv_chain : tl_crc32_cv_body = chain 0 (splitN 64 tl_crc32_cv_body).1 (splitN 64 tl_crc32_cv_body).2 := rfl
example : (splitN 64 tl_crc32_cv_body).1.length = 9 := rfl

/-- Block 9, `return`, is the chain's default, and it is V1's `cRet` (it holds no memory op, so `--cap-var` inserts nothing). -/
theorem cv_default : (splitN 64 tl_crc32_cv_body).2 = cRet := rfl

theorem FatCv_subst (k : Nat) (v : Atom₂) : Atom.subst FatCv k v = FatCv :=
  Atom.subst_wfB FatCv v (n := 0) rfl (Nat.zero_le k)

/-- The triple from block k's entry: the state is V1's (`sC`), with the caps in the same two slots. -/
def TCv (b t : Int) (Lb : Nat) (fb ft : Int → Int) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatCv (sC k c l rv ca la o b t)) (PostC b t Lb fb ft)

theorem goCv {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatCv)) = some (.const (.int k)))
    (hb : (splitN 64 tl_crc32_cv_body).1[k]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatCv) Q) : Triple P (.app FatCv a) Q :=
  enter k cv_chain ha hv hb h

theorem goRCv {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatCv)) = some (.const (.int 9)))
    (h : Triple P (((raiseT cRet).subst 0 v).subst 0 FatCv) Q) : Triple P (.app FatCv a) Q := by
  rw [← cv_default] at h
  exact enter_default 9 cv_chain ha hv rfl h

theorem jCv {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatCv a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatCv a) Q :=
  jump_congr h ha ha'

section
variable (b t : Int) (Lb : Nat) (fb ft : Int → Int)

theorem v9 (c l rv ca la : BitVec 64) (o : Int) : TCv b t Lb fb ft 9 c l rv ca la o := by
  unfold TCv; refine goRCv rfl rfl ?_; vnorm FatCv_subst
  exact ret_rule' rfl (fun _ h => h)

theorem v8 (c l rv ca la : BitVec 64) (o : Int) : TCv b t Lb fb ft 8 c l rv ca la o := by
  unfold TCv; refine goCv 8 rfl rfl rfl ?_; vrunC FatCv_subst
  exact jCv (v9 b t Lb fb ft _ _ _ _ _ _) rfl rfl

/-- The tail `while (len)` (blocks 6, 7): o + la = len0. -/
theorem v6 (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TCv b t Lb fb ft 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o hk ho hinv
    unfold TCv; refine goCv 6 rfl rfl rfl ?_; vrunC FatCv_subst
    exact jCv (v8 b t Lb fb ft _ _ _ _ _ _) rfl rfl
  | succ k ih =>
    intro ca la o hk ho hinv
    unfold TCv; refine goCv 6 rfl rfl rfl ?_; vrunC FatCv_subst
    refine goCv 7 rfl rfl rfl ?_; vrunC FatCv_subst
    refine jCv (ih _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show _ + ((la + 18446744073709551615#64).toNat : Int) = len
      rw [toNat_dec64 la (by omega)]; omega

/-- The unrolled `while (len >= 8)` (blocks 3, 4; exit 5 → 6): o + la = len0. -/
theorem v3 (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TCv b t Lb fb ft 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o hk ho hinv
    unfold TCv; refine goCv 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · vrunC FatCv_subst
      refine goCv 4 rfl rfl rfl ?_; vrunC FatCv_subst
      refine jCv (ih _ ?_ _ _ _ rfl (by omega) ?_) rfl rfl
      · show (la - 8#64).toNat < k
        rw [toNat_sub64 la 8 (by omega) h8]; omega
      · show _ + ((la - 8#64).toNat : Int) = len
        rw [toNat_sub64 la 8 (by omega) h8]; omega
    · vrunC FatCv_subst
      refine goCv 5 rfl rfl rfl ?_; vrunC FatCv_subst
      exact jCv (v6 b t Lb fb ft len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

/-- Block 0 (the folded null test), then block 2's pre-conditioning, then the unrolled loop at o = 0. -/
theorem v0 (len : Int) (hL : len ≤ Lb) (c l rv ca la : BitVec 64) (o : Int) (hl : (l.toNat : Int) = len) :
    TCv b t Lb fb ft 0 c l rv ca la o := by
  unfold TCv; refine goCv 0 rfl rfl rfl ?_; vrunC FatCv_subst
  refine goCv 2 rfl rfl rfl ?_; vrunC FatCv_subst
  exact jCv (v3 b t Lb fb ft len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

end

/-- The lifted cap-var program, OPEN over Γ₀ = [CAP_crc_table, CAP_buf] (index 0 first). -/
def eCv (crc len : Int) : Tm₂ := raiseT (tl_crc32_cv crc len)

/-- Its CLOSED instance: Γ₀ index 0 (the table) by g, then index 1 (buf, now index 0) by b. -/
def eCv' (crc b len g : Int) : Tm₂ := ((eCv crc len).subst 0 (.const (.cap g) : Atom₂)).subst 0 (.const (.cap b) : Atom₂)

set_option maxRecDepth 200000 in
/-- CC1: the closed instance folds to the entry with the dispatcher's fix atom as `FatCv` and the caps in the state's two slots
  (spliced by tools/splice_entry_cv.py, the substitution-aware copy of splice_entry.py, never typed). -/
theorem eCv'_eq (crc b len g : Int) : eCv' crc b len g =
    .letOp (.m (.ofInt .w64)) [(.const (.int crc))] tunit (.letOp (.m (.ofInt .w64)) [(.const (.int len))] tunit (.app FatCv (.pair (.const (.int 0)) (.pair (.var 1) (.pair (.var 0) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.cap b)) (.pair (.const (.cap g)) (.const (.int 0))))))))))))) := rfl

/-- CC2: zlib's original crc32_z is memory-safe at L2 over T's `--cap-var` term, closed by the buffer's and the table's caps: row
  557's `crc32_safe` statement (hlen alone, no hypothesis on any cell's value) over `eCv'`. -/
theorem crc32_cv_safe (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb + 1) :
    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCv' crc b len g) (PostC b g Lb fb fg) := by
  rw [eCv'_eq]
  vrunC FatCv_subst
  exact jCv (v0 b g Lb fb fg ((BitVec.ofInt 64 len).toNat) (by omega) _ _ _ _ _ _ (by rfl)) rfl rfl

end Brownfield.CVSB

#print axioms Brownfield.CVSB.eCv'_eq
#print axioms Brownfield.CVSB.v3
#print axioms Brownfield.CVSB.crc32_cv_safe
