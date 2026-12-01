/-
  STATUS-vir row 530 (PREDICTIONS-ADLER-TRIPLE): zlib adler32_z's memory-safety triple at L2, on the block stepper (Stepper.lean),
  over T's UNMODIFIED term (TL_adler.lean, generated). Built bottom-up, one lemma per block entry. Every VALUE slot (adler, sum2,
  retval) is universally quantified, so safety is value-free: a branch on a value splits (`ite_both`) and both arms are proved.
  Only the length slot, the offset and n carry facts.
-/
import Brownfield.Stepper
import Brownfield.TL_adler

namespace Brownfield
open VIRC VIRL1 VIRL2

def DlA : Tm₂ := raiseT tl_adler_body
def FatA : Atom₂ := .fix tunit tunit DlA

/-- AD1: T's dispatcher for adler32_z is a `chain` of 30 tested blocks and a default (kernel-checked, every tag). -/
theorem ad_chain : tl_adler_body = chain 0 (splitN 64 tl_adler_body).1 (splitN 64 tl_adler_body).2 := rfl
example : (splitN 64 tl_adler_body).1.length = 30 := rfl

/-- Block 30, `return`, is the chain's default: `ret` of the retval slot. -/
def adRet : Code := .ret (.fst (.snd (.snd (.snd (.var 0)))))
theorem ad_default : (splitN 64 tl_adler_body).2 = adRet := rfl

theorem FatA_subst (k : Nat) (v : Atom₂) : Atom.subst FatA k v = FatA :=
  Atom.subst_wfB FatA v (n := 0) rfl (Nat.zero_le k)

def bv (x : BitVec 64) : Atom₂ := .const (.bits .w64 x)

/-- T's state: the tag, then [adler, len, retval, adler.addr, len.addr, sum2, n, buf.addr's offset, buf's capability]. -/
def sA (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o b : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv a) (.pair (bv l) (.pair (bv rv) (.pair (bv ad) (.pair (bv la) (.pair (bv s2)
    (.pair (.const (.bits .w32 n)) (.pair (.const (.int o)) (.pair (.const (.cap b)) (.const (.int 0)))))))))))

/-- Safety: no fault (the Triple's first half), and the region unchanged, whatever the result. -/
def PostA (b : Int) (L : Nat) (f : Int → Int) : Atom₂ → Assn := fun _ => RegionAt b L f

/-- The triple from block k's entry. -/
def TA (b : Int) (L : Nat) (f : Int → Int) (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : Prop :=
  Triple (RegionAt b L f) (.app FatA (sA k a l rv ad la s2 n o b)) (PostA b L f)

theorem goA {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatA)) = some (.const (.int t)))
    (hb : (splitN 64 tl_adler_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatA) Q) : Triple P (.app FatA a) Q :=
  enter t ad_chain ha hv hb h

theorem goR {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatA)) = some (.const (.int 30)))
    (h : Triple P (((raiseT adRet).subst 0 v).subst 0 FatA) Q) : Triple P (.app FatA a) Q := by
  rw [← ad_default] at h
  exact enter_default 30 ad_chain ha hv rfl h

theorem jA {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatA a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatA a) Q :=
  jump_congr h ha ha'

section
variable (b : Int) (L : Nat) (f : Int → Int)

theorem b30 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 30 a l rv ad la s2 n o := by
  unfold TA; refine goR rfl rfl ?_; vnorm FatA_subst
  exact ret_rule' rfl (fun _ h => h)

theorem b29 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 29 a l rv ad la s2 n o := by
  unfold TA; refine goA 29 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b30 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b28 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 28 a l rv ad la s2 n o := by
  unfold TA; refine goA 28 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b29 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b14 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 14 a l rv ad la s2 n o := by
  unfold TA; refine goA 14 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b30 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b13 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 13 a l rv ad la s2 n o := by
  unfold TA; refine goA 13 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b14 b L f _ _ _ _ _ _ _ _) rfl rfl

/-- A VALUE branch (`65521 ≤ adler`): both arms. -/
theorem b12 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 12 a l rv ad la s2 n o := by
  unfold TA; refine goA 12 rfl rfl rfl ?_; vrun FatA_subst
  · exact jA (b13 b L f _ _ _ _ _ _ _ _) rfl rfl
  · exact jA (b14 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b5 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 5 a l rv ad la s2 n o := by
  unfold TA; refine goA 5 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b30 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b4 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 4 a l rv ad la s2 n o := by
  unfold TA; refine goA 4 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b5 b L f _ _ _ _ _ _ _ _) rfl rfl

/-- A VALUE branch (`65521 ≤ sum2`): both arms. -/
theorem b3 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 3 a l rv ad la s2 n o := by
  unfold TA; refine goA 3 rfl rfl rfl ?_; vrun FatA_subst
  · exact jA (b4 b L f _ _ _ _ _ _ _ _) rfl rfl
  · exact jA (b5 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b2 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 2 a l rv ad la s2 n o := by
  unfold TA; refine goA 2 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b3 b L f _ _ _ _ _ _ _ _) rfl rfl

/-- The `len == 1` path's one load, buf[o + 0], then a VALUE branch (`65521 ≤ adler`). -/
theorem b1 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (ho : 0 ≤ o) (hoL : o < L) :
    TA b L f 1 a l rv ad la s2 n o := by
  unfold TA; refine goA 1 rfl rfl rfl ?_; vrun FatA_subst
  · exact jA (b2 b L f _ _ _ _ _ _ _ _) rfl rfl
  · exact jA (b3 b L f _ _ _ _ _ _ _ _) rfl rfl

end

end Brownfield
