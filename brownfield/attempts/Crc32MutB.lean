/-
  STATUS-vir row 555 (PREDICTIONS-CRC32-TRIPLE): zlib crc32_z_V1's memory-safety triple at L2 (the table a parameter, zlib's
  configuration without W), on the block stepper, over T's UNMODIFIED non-movechk term (TL_crc32_v1.lean, generated). One lemma per
  reachable block entry, GreenAdler's shape. Every VALUE slot (crc, crc.addr, retval) is universally quantified: safety is
  value-free. The len slot and buf's offset carry o + len = len0 ≤ Lb. The table index `toIntS (x & 0xff)` is bounded by and255,
  applied by a local stepper step (vrunC); the library stepper is unchanged.
-/
import Brownfield.Stepper
import Brownfield.TL_crc32_v1

namespace Brownfield.CR
open VIRC VIRL1 VIRL2

def DlC : Tm₂ := raiseT tl_crc32_v1_body
def FatC : Atom₂ := .fix tunit tunit DlC

/-- T's dispatcher for crc32_z_V1 is a `chain` of 9 tested blocks and a default (kernel-checked, every tag). -/
theorem cc_chain : tl_crc32_v1_body = chain 0 (splitN 64 tl_crc32_v1_body).1 (splitN 64 tl_crc32_v1_body).2 := rfl
example : (splitN 64 tl_crc32_v1_body).1.length = 9 := rfl

/-- Block 9, `return`, is the chain's default: `ret` of the retval slot (spliced by tools/splice_default.py, never typed). -/
def cRet : Code := (.ret (.fst (.snd (.snd (.snd (.var 0))))))
theorem cc_default : (splitN 64 tl_crc32_v1_body).2 = cRet := rfl

theorem FatC_subst (k : Nat) (v : Atom₂) : Atom.subst FatC k v = FatC :=
  Atom.subst_wfB FatC v (n := 0) rfl (Nat.zero_le k)

def bv (x : BitVec 64) : Atom₂ := .const (.bits .w64 x)

/-- T's state: the tag, then [crc, len, retval, crc.addr, len.addr], buf.addr's offset, buf's and crc_table's capabilities. -/
def sC (k : Nat) (c l rv ca la : BitVec 64) (o b t : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv c) (.pair (bv l) (.pair (bv rv) (.pair (bv ca) (.pair (bv la) (.pair (.const (.int o))
    (.pair (.const (.cap b)) (.pair (.const (.cap t)) (.const (.int 0))))))))))

/-- Safety: no fault, and both regions unchanged, whatever the result. -/
def PostC (b t : Int) (Lb : Nat) (fb ft : Int → Int) : Atom₂ → Assn := fun _ => RegionAt b Lb fb ∗ RegionAt t 256 ft

/-- The triple from block k's entry. -/
def TC (b t : Int) (Lb : Nat) (fb ft : Int → Int) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatC (sC k c l rv ca la o b t)) (PostC b t Lb fb ft)

theorem goC {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int k)))
    (hb : (splitN 64 tl_crc32_v1_body).1[k]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatC) Q) : Triple P (.app FatC a) Q :=
  enter k cc_chain ha hv hb h

theorem goRC {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int 9)))
    (h : Triple P (((raiseT cRet).subst 0 v).subst 0 FatC) Q) : Triple P (.app FatC a) Q := by
  rw [← cc_default] at h
  exact enter_default 9 cc_chain ha hv rfl h

theorem jC {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatC a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatC a) Q :=
  jump_congr h ha ha'

/-- CS3, the mask bound, stated as `ldR`'s side condition at a table load: the index `0 + toIntS (x & 0xff)` lies in [0, 256). -/
theorem and255 (x : BitVec 64) :
    0 ≤ 0 + (Bin.and.ap x 255#Width.w64.n).toInt ∧ 0 + (Bin.and.ap x 255#Width.w64.n).toInt < ((256 : Nat) : Int) := by
  have h : (x &&& 255#64).toNat ≤ 255 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hi : (x &&& 255#64).toInt = ((x &&& 255#64).toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h) (by decide))
  show 0 ≤ 0 + (x &&& 255#64).toInt ∧ 0 + (x &&& 255#64).toInt < ((256 : Nat) : Int)
  rw [hi]; omega

/-- The stepper with one more step: a load from the table (the right region) whose side condition is and255's. -/
macro "vstepC" : tactic => `(tactic| first | vstep | (refine ldR rfl (and255 _) ?_))
syntax "vrunC " ident : tactic
macro_rules
  | `(tactic| vrunC $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepC; try vnorm $h))))

section
variable (b t : Int) (Lb : Nat) (fb ft : Int → Int)

theorem c9 (c l rv ca la : BitVec 64) (o : Int) : TC b t Lb fb ft 9 c l rv ca la o := by
  unfold TC; refine goRC rfl rfl ?_; vnorm FatC_subst
  exact ret_rule' rfl (fun _ h => h)

/-- Block 8 (while.end71): retval := crc ^ 0xffffffff, then return. -/
theorem c8 (c l rv ca la : BitVec 64) (o : Int) : TC b t Lb fb ft 8 c l rv ca la o := by
  unfold TC; refine goC 8 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c9 b t Lb fb ft _ _ _ _ _ _) rfl rfl

/-- The tail `while (len)` (blocks 6, 7; one byte and one table entry a trip): o + la = len0. -/
theorem c6 (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TC b t Lb fb ft 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o hk ho hinv
    unfold TC; refine goC 6 rfl rfl rfl ?_; vrunC FatC_subst
    exact jC (c8 b t Lb fb ft _ _ _ _ _ _) rfl rfl
  | succ k ih =>
    intro ca la o hk ho hinv
    unfold TC; refine goC 6 rfl rfl rfl ?_; vrunC FatC_subst
    refine goC 7 rfl rfl rfl ?_; vrunC FatC_subst
    refine jC (ih _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show _ + ((la + 18446744073709551615#64).toNat : Int) = len
      rw [toNat_dec64 la (by omega)]; omega

/-- The unrolled `while (len >= 8)` (blocks 3, 4: eight bytes and eight table entries a trip; exit 5 → 6): o + la = len0. -/
theorem c3 (len : Int) (hL : len ≤ Lb) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TC b t Lb fb ft 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o hk ho hinv
    unfold TC; refine goC 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · vrunC FatC_subst
      refine goC 4 rfl rfl rfl ?_; vrunC FatC_subst
      refine jC (ih _ ?_ _ _ _ rfl (by omega) ?_) rfl rfl
      · show (la - 8#64).toNat < k
        rw [toNat_sub64 la 8 (by omega) h8]; omega
      · show _ + ((la - 8#64).toNat : Int) = len
        rw [toNat_sub64 la 8 (by omega) h8]; omega
    · vrunC FatC_subst
      refine goC 5 rfl rfl rfl ?_; vrunC FatC_subst
      exact jC (c6 b t Lb fb ft len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

/-- Block 0 (the folded null test: buf is a capability), then block 2's pre-conditioning, then the unrolled loop at o = 0. -/
theorem c0 (len : Int) (hL : len ≤ Lb) (c l rv ca la : BitVec 64) (o : Int) (hl : (l.toNat : Int) = len) :
    TC b t Lb fb ft 0 c l rv ca la o := by
  unfold TC; refine goC 0 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 2 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c3 b t Lb fb ft len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

end

/-- The lifted program: T's term for `crc32_z_V1(crc, buf, len, crc_table)`. -/
def eCrcV1 (crc b len t : Int) : Tm₂ := raiseT (tl_crc32_v1 crc b len t)

/-- The entry with the dispatcher's fix atom FOLDED as `FatC` (spliced by tools/splice_entry.py, never typed). -/
theorem eCrcV1_eq (crc b len t : Int) : eCrcV1 crc b len t =
    .letOp (.m (.ofInt .w64)) [(.const (.int crc))] tunit (.letOp (.m (.ofInt .w64)) [(.const (.int len))] tunit (.app FatC (.pair (.const (.int 0)) (.pair (.var 1) (.pair (.var 0) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.cap b)) (.pair (.const (.cap t)) (.const (.int 0))))))))))))) := rfl

/-- CS1: crc32_z_V1 (zlib's crc32_z without W, the table a parameter) is memory-safe at L2 over T's term. From buf's region (at least
  len's size_t reading of cells) and the table's (256 cells), no run faults and both regions are unchanged. No hypothesis on any
  cell's value. -/
theorem crc32_v1_safe (crc len b t : Int) (Lb : Nat) (fb ft : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb + 1) :
    Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (eCrcV1 crc b len t) (PostC b t Lb fb ft) := by
  rw [eCrcV1_eq]
  vrunC FatC_subst
  exact jC (c0 b t Lb fb ft ((BitVec.ofInt 64 len).toNat) (by omega) _ _ _ _ _ _ (by rfl)) rfl rfl

end Brownfield.CR

#print axioms Brownfield.CR.and255
#print axioms Brownfield.CR.c3
#print axioms Brownfield.CR.crc32_v1_safe
