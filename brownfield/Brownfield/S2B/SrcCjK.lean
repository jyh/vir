/-
  row 1053, the first build (PREDICTIONS-CJSON-X86-S3-TEST): stage 3 of cJSON_Minify v1.7.10 by the NUMBER OF STEPS, the frame and two blocks. Written before its build.
  Stage 3 says that every state which a run of T's hardened term reaches has its numbers in range. Here it is said by the count (`RN k`, S2B/SrcRK.lean), for a block's entry, on every store with
  region map R, at every state of the two indices with 0 ≤ into ≤ json ≤ L, the four flags free: `KI`. A block lemma takes `KI k` of the blocks it jumps to and gives `KI (k + 1)` of its own. No
  cell is named, and no measure: the cycle of 17 blocks on which no index moves is no obstacle to an induction on k.
  THE TEST (PRICE-CJSON Addendum 5, as rows 1055 and 1058 changed it): the two heaviest kinds of block, with the two index bounds in the context and no more.
  - `k39`, a copy: a load at json, a store at into, both guards of T's hardened increments decided from 0 ≤ into ≤ json, then block 40 at into + 1 and json + 1.
  - `k13`, a test with two exits: a load at json + 1, a test on the loaded byte split, then block 14 or block 20 at the same indices.
  With them `k48`, the return, which row 1060's probe had. NOT HERE: the other 46 blocks, the family over all 49 and `SrcInRange` of the closed instance. No heartbeat limit is raised.
-/
import Brownfield.S2B.SrcRK
import Brownfield.GreenCjJ

namespace Brownfield.SRCCJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.RNK Brownfield.CJV

/-- Block n's entry has its heads in range for k steps, on every store with region map R. -/
def KC (R : Finmap (fun _ : Int => Nat)) (p : Int) (k n : Nat) (w j : Int) (b1 b2 b3 b4 : Bool) : Prop :=
  ∀ σ : Store, σ.R = R → RN k (.app FatC (sC n w j p b1 b2 b3 b4), σ)

/-- The one statement for all blocks: `KC` at every state with 0 ≤ into ≤ json ≤ L. -/
def KI (R : Finmap (fun _ : Int => Nat)) (p : Int) (L : Nat) (k n : Nat) (w j : Int) (b1 b2 b3 b4 : Bool) : Prop :=
  0 ≤ w → w ≤ j → j ≤ (L : Int) → KC R p k n w j b1 b2 b3 b4

/-- Into block t: its body for k steps is the jump to it for k + 1. -/
theorem goK {k : Nat} {σ : Store} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int t)))
    (hb : (splitN 96 cjson_minify_mcvj_body).1[t]? = some c)
    (h : RN k (((raiseT c).subst 0 v).subst 0 FatC, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatC) := by first | exact inR_of_noPrim rfl | hinr [sC])
    (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | hinr [sC]) : RN (k + 1) (.app FatC a, σ) :=
  enterRN t cj_chain ha hv hb hI hA h

/-- Into the default (block 48, the return). -/
theorem goRK {k : Nat} {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int 48)))
    (h : RN k (((raiseT dRetC).subst 0 v).subst 0 FatC, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatC) := by first | exact inR_of_noPrim rfl | hinr [sC])
    (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | hinr [sC]) : RN (k + 1) (.app FatC a, σ) := by
  rw [← cj_default] at h
  exact enter_defaultRN 48 cj_chain ha hv rfl hI hA h

/-- A jump: the count is the same. -/
theorem jK {k : Nat} {σ : Store} {a a' v : Atom₂} (h : RN k (.app FatC a', σ)) (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v)
    (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | hinr [sC]) : RN k (.app FatC a, σ) :=
  jumpRN h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (p : Int) (L : Nat) (hf : R.lookup p = some L) (hL : L ≤ 2 ^ 60)
include hf hL

/-- Block 48 (the default): the return. -/
theorem k48 (k : Nat) (w j : Int) (b1 b2 b3 b4 : Bool) : KC R p (k + 1) 48 w j b1 b2 b3 b4 := by
  intro σ hσ
  have h : RN k (((raiseT dRetC).subst 0 (sC 48 w j p b1 b2 b3 b4)).subst 0 FatC, σ) := rn_ret (inR_of_noPrim rfl)
  exact goRK rfl rfl h

/-- Block 39, a copy: the byte at json is loaded and stored at into; then block 40 at into + 1 and json + 1. -/
theorem k39 (k : Nat) (w j : Int) (b1 b2 b3 b4 : Bool) (H40 : KI R p L k 40 (w + 1) (j + 1) b1 b2 b3 b4) : KI R p L (k + 1) 39 w j b1 b2 b3 b4 := by
  intro hw0 hwj hjL σ hσ
  have h60 : L ≤ 1152921504606846976 := hL
  have hj0 : 0 ≤ j := by omega
  refine goK 39 rfl rfl rfl ?_; vrunKNJ FatC_subst
  all_goals exact jK (H40 (by omega) (by omega) (by omega) _ (by assumption)) rfl rfl

/-- Block 13, a test with two exits: the byte at json + 1 is loaded and tested (split); then block 14 or block 20, at the same indices. -/
theorem k13 (k : Nat) (w j : Int) (b1 b2 b3 b4 : Bool) (H14 : KI R p L k 14 w j b1 b2 b3 b4) (H20 : KI R p L k 20 w j b1 b2 b3 b4) : KI R p L (k + 1) 13 w j b1 b2 b3 b4 := by
  intro hw0 hwj hjL σ hσ
  have h60 : L ≤ 1152921504606846976 := hL
  have hj0 : 0 ≤ j := by omega
  refine goK 13 rfl rfl rfl ?_; vrunKNJ FatC_subst
  all_goals first
    | exact jK (H14 hw0 hwj hjL _ (by assumption)) rfl rfl
    | exact jK (H20 hw0 hwj hjL _ (by assumption)) rfl rfl

end

end Brownfield.SRCCJ

#print axioms Brownfield.SRCCJ.k48
#print axioms Brownfield.SRCCJ.k39
#print axioms Brownfield.SRCCJ.k13
