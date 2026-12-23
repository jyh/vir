/-
  STATUS-vir row 561 (PREDICTIONS-CRC32-MC CM1, CM3): zlib's ORIGINAL crc32_z memory-safe at L2 over T's PROBED term
  (TL_crc32_mcj.lean: --layer --no-default --movechk-join, row 558), where every `*buf++` is followed by C's one-past-the-end probe
  `letE (ite (o' = 0) (ret 0) (load [buf, o' − 1]; ret 0)) rest`. GreenCrc32's proof, with one local rule: `letP` (L2's letE_rule,
  the bound term's postcondition its precondition), applied by a local step that also closes the probe's `ret 0`. The probe's test is
  decided by the stepper (o' = o + 1 with 0 ≤ o), and its load is bounded like the byte load that follows it. The 8-round block has
  its own lemma (the heartbeats card: the term grew).
-/
import Brownfield.GreenCrc32
import Brownfield.TL_crc32_mcj

namespace Brownfield.CMB
open VIRC VIRL1 VIRL2
open Brownfield.CR (sC bv and255)

def DlM : Tm₂ := raiseT tl_crc32_mcj_body
def FatM : Atom₂ := .fix tunit tunit DlM

theorem cm_chain : tl_crc32_mcj_body = chain 0 (splitN 64 tl_crc32_mcj_body).1 (splitN 64 tl_crc32_mcj_body).2 := rfl
example : (splitN 64 tl_crc32_mcj_body).1.length = 9 := rfl

/-- Block 9, `return`, is the chain's default (spliced by tools/splice_default.py, never typed). -/
def mRet : Code := (.ret (.fst (.snd (.snd (.snd (.var 0))))))
theorem cm_default : (splitN 64 tl_crc32_mcj_body).2 = mRet := rfl

theorem FatM_subst (k : Nat) (v : Atom₂) : Atom.subst FatM k v = FatM :=
  Atom.subst_wfB FatM v (n := 0) rfl (Nat.zero_le k)

def PostM (b g : Int) (Lb : Nat) (fb fg : Int → Int) : Atom₂ → Assn := fun _ => RegionAt b Lb fb ∗ RegionAt g 256 fg

def TM (b g : Int) (Lb : Nat) (fb fg : Int → Int) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (.app FatM (sC k c l rv ca la o b g)) (PostM b g Lb fb fg)

theorem goM {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatM)) = some (.const (.int k)))
    (hb : (splitN 64 tl_crc32_mcj_body).1[k]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatM) Q) : Triple P (.app FatM a) Q :=
  enter k cm_chain ha hv hb h

theorem goRM {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatM)) = some (.const (.int 9)))
    (h : Triple P (((raiseT mRet).subst 0 v).subst 0 FatM) Q) : Triple P (.app FatM a) Q := by
  rw [← cm_default] at h
  exact enter_default 9 cm_chain ha hv rfl h

theorem jM {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatM a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatM a) Q :=
  jump_congr h ha ha'

/-- CM3's one rule: a statement whose postcondition is its precondition (the probe), then the rest. -/
theorem letP {P : Assn} {τ : Ty₂} {e₁ e₂ : Tm₂} {R : Atom₂ → Assn} (h₁ : Triple P e₁ (fun _ => P))
    (h₂ : ∀ v, Triple P (e₂.subst 0 v) R) : Triple P (.letE τ e₁ e₂) R :=
  letE_rule h₁ h₂

/-- The stepper with row 555's table load, the probe's letE (letP) and its `ret 0`. -/
macro "vstepM" : tactic => `(tactic| first
  | vstep
  | (refine ldR rfl (and255 _) ?_)
  | (refine letP ?_ (fun _ => ?_))
  | (exact ret_rule' rfl (fun _ h => h)))
syntax "vrunM " ident : tactic
macro_rules
  | `(tactic| vrunM $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepM; try vnorm $h))))

section
variable (b g : Int) (Lb : Nat) (fb fg : Int → Int)

theorem m9 (c l rv ca la : BitVec 64) (o : Int) : TM b g Lb fb fg 9 c l rv ca la o := by
  unfold TM; refine goRM rfl rfl ?_; vnorm FatM_subst
  exact ret_rule' rfl (fun _ h => h)

theorem m8 (c l rv ca la : BitVec 64) (o : Int) : TM b g Lb fb fg 8 c l rv ca la o := by
  unfold TM; refine goM 8 rfl rfl rfl ?_; vrunM FatM_subst
  exact jM (m9 b g Lb fb fg _ _ _ _ _ _) rfl rfl

/-- The tail (blocks 6, 7): one byte, one probe, one table entry a trip. -/
theorem m6 (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TM b g Lb fb fg 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o hk ho hinv
    unfold TM; refine goM 6 rfl rfl rfl ?_; vrunM FatM_subst
    exact jM (m8 b g Lb fb fg _ _ _ _ _ _) rfl rfl
  | succ k ih =>
    intro ca la o hk ho hinv
    unfold TM; refine goM 6 rfl rfl rfl ?_; vrunM FatM_subst
    refine goM 7 rfl rfl rfl ?_; vrunM FatM_subst
    refine jM (ih _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show _ + ((la + 18446744073709551615#64).toNat : Int) = len
      rw [toNat_dec64 la (by omega)]; omega

/-- ONE trip of the unrolled block (block 4): `len -= 8`, eight bytes with eight probes, into block 3 (its own declaration). -/
theorem m4 (len : Int) (hL : len ≤ Lb) (c l rv ca la : BitVec 64) (o : Int) (ho : 0 ≤ o) (h8 : 8 ≤ la.toNat)
    (hinv : o + la.toNat = len)
    (K : ∀ (ca' la' : BitVec 64) (o' : Int), 0 ≤ o' → o' + la'.toNat = len → la'.toNat = la.toNat - 8 →
      TM b g Lb fb fg 3 c l rv ca' la' o') : TM b g Lb fb fg 4 c l rv ca la o := by
  unfold TM; refine goM 4 rfl rfl rfl ?_; vrunM FatM_subst
  refine jM (K _ _ _ (by omega) ?_ ?_) rfl rfl
  · show _ + ((la - 8#64).toNat : Int) = len
    rw [toNat_sub64 la 8 (by omega) h8]; omega
  · show (la - 8#64).toNat = la.toNat - 8
    exact toNat_sub64 la 8 (by omega) h8

/-- The unrolled `while (len >= 8)` (block 3), by strong induction on len's slot; exit through block 5 to the tail. -/
theorem m3 (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TM b g Lb fb fg 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o hk ho hinv
    unfold TM; refine goM 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · vrunM FatM_subst
      exact jM (m4 b g Lb fb fg len hL _ _ _ _ _ _ ho h8 hinv
        (fun ca' la' o' ho' hinv' hla' => ih la'.toNat (by omega) ca' la' o' rfl ho' hinv')) rfl rfl
    · vrunM FatM_subst
      refine goM 5 rfl rfl rfl ?_; vrunM FatM_subst
      exact jM (m6 b g Lb fb fg len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

theorem m0 (len : Int) (hL : len ≤ Lb) (c l rv ca la : BitVec 64) (o : Int) (hl : (l.toNat : Int) = len) :
    TM b g Lb fb fg 0 c l rv ca la o := by
  unfold TM; refine goM 0 rfl rfl rfl ?_; vrunM FatM_subst
  refine goM 2 rfl rfl rfl ?_; vrunM FatM_subst
  exact jM (m3 b g Lb fb fg len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

end

/-- The lifted program: T's PROBED term for the original `crc32_z(crc, buf, len)`, the global's cap g its trailing argument. -/
def eCrcM (crc b len g : Int) : Tm₂ := raiseT (tl_crc32_mcj crc b len g)

/-- The entry with the dispatcher's fix atom FOLDED as `FatM` (spliced by tools/splice_entry.py, never typed). -/
theorem eCrcM_eq (crc b len g : Int) : eCrcM crc b len g =
    .letOp (.m (.ofInt .w64)) [(.const (.int crc))] tunit (.letOp (.m (.ofInt .w64)) [(.const (.int len))] tunit (.app FatM (.pair (.const (.int 0)) (.pair (.var 1) (.pair (.var 0) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.cap b)) (.pair (.const (.cap g)) (.const (.int 0))))))))))))) := rfl

/-- CM1: the original crc32_z is memory-safe at L2 over T's PROBED term (every `*buf++` checked against C's one-past-the-end rule),
  on hlen alone, value-free. -/
theorem crc32_mcj_safe (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb + 1) :
    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCrcM crc b len g) (PostM b g Lb fb fg) := by
  rw [eCrcM_eq]
  vrunM FatM_subst
  exact jM (m0 b g Lb fb fg ((BitVec.ofInt 64 len).toNat) (by omega) _ _ _ _ _ _ (by rfl)) rfl rfl

end Brownfield.CMB

#print axioms Brownfield.CMB.m4
#print axioms Brownfield.CMB.crc32_mcj_safe
