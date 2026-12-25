/-
  row 1053, build 4 (PREDICTIONS-CJSON-X86-S3-REDS; written before its build): the reds of stage 3 of cJSON_Minify v1.7.10. Two mutants and two controls, one namespace each, one elaboration.
  Stage 3 (Brownfield/S2B/SrcCj.lean) says of each block: from the whole family at k steps, `KI` of this block at k + 1, where `KI` is `KC` at every state with 0 ≤ into ≤ json ≤ L. Nothing in that
  file shows that a block lemma can fail. Here the lemma of block 39 (a copy: T's guard on json + 1, a load at json, a store at into, block 40 at into + 1 and json + 1) is written three more times.
  THE TEXT of A, B and D is b39's own, with ONE line more: after the walk, `all_goals (show RN _ (.app FatC _, _))`, which says that every goal the walk leaves is a jump. D shows that the line passes
  where the walk ends at a jump. Without it a walk that stops early meets b39's closing `exact jS …` at a goal that is no jump, and what Lean logs there is more than one thing.
  - A, MUTANT, the statement without `j ≤ L` (`KIa`: 0 ≤ into ≤ json and no more). Predicted RED: block 39's first head tests `json + 1`, before any load, and with no upper bound on json that sum is
    not shown in range; no rule of the stepper applies, the walk does not move, and the new line fails at the block's first test. ONE error, at the line marked SITE A.
  - B, MUTANT, the count: `KI` of block 39 at k + 2 from the family at k. Predicted RED: the jump into block 39 spends one step and the family gives block 40 at k only. ONE error, at the line marked
    SITE B (b39's closing line), the walk having ended at the jump.
  - C, CONTROL, GREEN: `¬ RN 1` of a term whose head adds 1 to 2^63 − 1, from S2B/SrcR.lean's `ctl_not_inR`. `RN` can be false.
  - D, CONTROL, GREEN: A's text with the bound `j ≤ 2^62` in place of `j ≤ L` (`KId`). Any bound that keeps json + 1 in range will do for this block: the load at json gives `json < L` for the jump.
    If D is red, A's red says nothing about the bound.
  Predicted: `saltbuild EXIT=1`, two errors, at the two marked lines; no error in C or D; `ctl_not_RN` and D's `m39` on at most the three standard axioms.
-/
import Brownfield.S2B.SrcCj

namespace Brownfield.R1053.A
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.RNK Brownfield.CJV Brownfield.SRCCJ

/-- MUTANT: `KI` without `j ≤ L`. -/
def KIa (R : Finmap (fun _ : Int => Nat)) (p : Int) (k n : Nat) (w j : Int) (c1 c2 c3 c4 : Bool) : Prop :=
  0 ≤ w → w ≤ j → KC R p k n w j c1 c2 c3 c4

section
variable (R : Finmap (fun _ : Int => Nat)) (p : Int) (L : Nat) (hf : R.lookup p = some L) (hL : L ≤ 2 ^ 60)
include hf hL

theorem m39 (k : Nat) (w j : Int) (c1 c2 c3 c4 : Bool) (H : ∀ (n : Nat) (w j : Int) (c1 c2 c3 c4 : Bool), n ≤ 48 → KIa R p k n w j c1 c2 c3 c4) : KIa R p (k + 1) 39 w j c1 c2 c3 c4 := by
  intro hw0 hwj σ hσ
  have h60 : L ≤ 1152921504606846976 := hL
  have hj0 : 0 ≤ j := by omega
  refine goK 39 rfl rfl rfl ?_; vrunKNJ FatC_subst
  all_goals (show RN _ (.app FatC _, _)) -- SITE A
  all_goals first
    | exact jS (H 40 (w + 1) (j + 1) _ _ _ _ (by omega) (by omega) (by omega) _ (by assumption)) rfl rfl

end

end Brownfield.R1053.A

namespace Brownfield.R1053.B
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.RNK Brownfield.CJV Brownfield.SRCCJ

section
variable (R : Finmap (fun _ : Int => Nat)) (p : Int) (L : Nat) (hf : R.lookup p = some L) (hL : L ≤ 2 ^ 60)
include hf hL

/-- MUTANT: block 39 at k + 2 from the family at k. -/
theorem m39 (k : Nat) (w j : Int) (c1 c2 c3 c4 : Bool) (H : ∀ (n : Nat) (w j : Int) (c1 c2 c3 c4 : Bool), n ≤ 48 → KI R p L k n w j c1 c2 c3 c4) : KI R p L (k + 2) 39 w j c1 c2 c3 c4 := by
  intro hw0 hwj hjL σ hσ
  have h60 : L ≤ 1152921504606846976 := hL
  have hj0 : 0 ≤ j := by omega
  refine goK 39 rfl rfl rfl ?_; vrunKNJ FatC_subst
  all_goals (show RN _ (.app FatC _, _))
  all_goals first
    | exact jS (H 40 (w + 1) (j + 1) _ _ _ _ (by omega) (by omega) (by omega) (by omega) _ (by assumption)) rfl rfl -- SITE B

end

end Brownfield.R1053.B

namespace Brownfield.R1053.C
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.RNK Brownfield.CJV Brownfield.SRCCJ

/-- CONTROL: `RN` can be false. A term whose head adds 1 to 2^63 − 1 has not even `RN 1`, on any store. -/
theorem ctl_not_RN (σ : Store) : ¬ RN 1 ((.ret (.prim .add [.const (.int (2 ^ 63 - 1)), .const (.int 1)]) : Tm₂), σ) := by
  intro h
  have h0 := h 0 Nat.zero_lt_one _ (Reach.refl 0 _)
  exact ctl_not_inR h0

end Brownfield.R1053.C

namespace Brownfield.R1053.D
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.RNK Brownfield.CJV Brownfield.SRCCJ

/-- CONTROL: `KI` with `j ≤ 2^62` in place of `j ≤ L`. -/
def KId (R : Finmap (fun _ : Int => Nat)) (p : Int) (k n : Nat) (w j : Int) (c1 c2 c3 c4 : Bool) : Prop :=
  0 ≤ w → w ≤ j → j ≤ 4611686018427387904 → KC R p k n w j c1 c2 c3 c4

section
variable (R : Finmap (fun _ : Int => Nat)) (p : Int) (L : Nat) (hf : R.lookup p = some L) (hL : L ≤ 2 ^ 60)
include hf hL

theorem m39 (k : Nat) (w j : Int) (c1 c2 c3 c4 : Bool) (H : ∀ (n : Nat) (w j : Int) (c1 c2 c3 c4 : Bool), n ≤ 48 → KId R p k n w j c1 c2 c3 c4) : KId R p (k + 1) 39 w j c1 c2 c3 c4 := by
  intro hw0 hwj hj62 σ hσ
  have h60 : L ≤ 1152921504606846976 := hL
  have hj0 : 0 ≤ j := by omega
  refine goK 39 rfl rfl rfl ?_; vrunKNJ FatC_subst
  all_goals (show RN _ (.app FatC _, _))
  all_goals first
    | exact jS (H 40 (w + 1) (j + 1) _ _ _ _ (by omega) (by omega) (by omega) (by omega) _ (by assumption)) rfl rfl

end

end Brownfield.R1053.D

#print axioms Brownfield.R1053.C.ctl_not_RN
#print axioms Brownfield.R1053.D.m39
