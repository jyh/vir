/-
  [row 735 stage 3, PREDICTIONS-HARDENED-KJ-2: DERIVED from SrcKv.lean by ordered renames for the HARDENED (`--poison-join`) count; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the five poison statements are stepped with no hand step]
  STATUS-vir row 722 cares_count stage 3 (PREDICTIONS-CARES-COUNT-SRC KR2, KR3, KR7): cares_count's cap-var closed instance
  `eKj'` (c-ares 1.11.0's VULNERABLE count) evaluates in-range atoms at EVERY configuration of its ⟶₂ run (`SrcInRange`), on every
  store in which name's region has length Ln ≤ 2⁶⁰. Nothing else is assumed: no cell value, no NoZ, no zero byte, no count bound.
  The state carries len, a `bits 32` word that no Int atom reads; its two checked adds (blocks 5 and 9, `chk addNsw .w32`) are
  stepped by SrcRW's `srcR_mopW`, which proves the continuation at EVERY word (an overflow is a stuck run), so len is erased.
  p, name's offset, is bounded by the loads' SUCCESS (`srcR_ldR`): 0 ≤ p ≤ Ln at block 1. One measure, (Ln − p).toNat, bounds
  the one loop: every pass loads name[p] at block 1 before block 6 adds 1 (block 4 adds one more after block 3 loads name[p + 1]).
  The negated tests (blocks 1, 3, 7, 8) are split by SrcRN's `inR_not_const`, block 2's data test as a constant; the movechk
  guards (blocks 4, 6) are decided from 0 ≤ p. ONE block per declaration; each block lemma takes its successors as hypotheses;
  the loop assembles them in term mode. Jump states are read from T's term (tools/block_map.py, PREDICTIONS-CARES-COUNT-SRC).
  The size function's SrcZv and p1's SrcUp (row 705) are the templates.
-/
import Brownfield.S2B.SrcRN
import Brownfield.S2B.SrcRW
import Brownfield.GreenCaresCountCvJ
import Brownfield.S2B.StepJ

namespace Brownfield.SRCKJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRW Brownfield.KJ
open Brownfield.CK (sK dRetK)
open Brownfield.CS (bv32)

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRK (R : Finmap (fun _ : Int => Nat)) (name : Int) (k : Nat) (ln : BitVec 32) (p : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatKj (sK k ln p name), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatKj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_cares_count_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatKj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatKj) := by hinr [Brownfield.CK.sK, Brownfield.CS.bv32])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CK.sK, Brownfield.CS.bv32]) : SrcInRange (.app FatKj a, σ) :=
  enterR k kj_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatKj)) = some (.const (.int 10)))
    (h : SrcInRange (((raiseT dRetK).subst 0 v).subst 0 FatKj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatKj) := by hinr [Brownfield.CK.sK, Brownfield.CS.bv32])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CK.sK, Brownfield.CS.bv32]) : SrcInRange (.app FatKj a, σ) := by
  rw [← kj_default] at h
  exact enter_defaultR 10 kj_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatKj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.CK.sK, Brownfield.CS.bv32]) :
    SrcInRange (.app FatKj a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (name : Int) (Ln : Nat) (hf : R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)
include hf hLn

/-- Block 10 (the default): `ret len`. -/
theorem k10R (ln : BitVec 32) (p : Int) : SRK R name 10 ln p := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold dRetK
  vrunRSNJ FatKj_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatKj_subst])

/-- Block 9 (if.then13): `len++` (`chk addNsw .w32`) by `srcR_mopW` at every word, then block 10. -/
theorem k9R (ln : BitVec 32) (p : Int) : SRK R name 9 ln p := by
  intro σ hσ
  refine goR 9 rfl rfl rfl ?_; vnorm FatKj_subst
  refine srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_)
  vrunRSNJ FatKj_subst
  exact jR (k10R R name Ln hf hLn y p _ (by assumption)) rfl rfl

/-- Block 8 (land.lhs.true8): name[p + (−1)] loaded, a NEGATED test (`!= '.'`), split: block 9 or block 10. -/
theorem k8R (ln : BitVec 32) (p : Int) (h0 : 0 ≤ p) (hpL : p < (Ln : Int)) : SRK R name 8 ln p := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 8 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  all_goals first
    | exact jR (k9R R name Ln hf hLn ln p _ (by assumption)) rfl rfl
    | exact jR (k10R R name Ln hf hLn ln p _ (by assumption)) rfl rfl

/-- Block 7 (for.end): name[0] loaded, a NEGATED test, split: block 8 or block 10. -/
theorem k7R (ln : BitVec 32) (p : Int) (h0 : 0 ≤ p) (hpL : p < (Ln : Int)) : SRK R name 7 ln p := by
  intro σ hσ
  refine goR 7 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  all_goals first
    | exact jR (k8R R name Ln hf hLn ln p h0 hpL _ (by assumption)) rfl rfl
    | exact jR (k10R R name Ln hf hLn ln p _ (by assumption)) rfl rfl

/-- Block 6 (for.inc): `p++` (the guard `p + 1 = 0` decided from 0 ≤ p; its probe reads name[p]), back to block 1 at p + 1. -/
theorem k6R (ln : BitVec 32) (p : Int) (h0 : 0 ≤ p) (hpL : p < (Ln : Int)) (H1 : SRK R name 1 ln (p + 1)) :
    SRK R name 6 ln p := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 6 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  exact jR (H1 _ (by assumption)) rfl rfl

/-- Block 5 (if.end): `len++` (`chk addNsw .w32`) by `srcR_mopW` at every word, then block 6. -/
theorem k5R (ln : BitVec 32) (p : Int) (H6 : ∀ ln' : BitVec 32, SRK R name 6 ln' p) : SRK R name 5 ln p := by
  intro σ hσ
  refine goR 5 rfl rfl rfl ?_; vnorm FatKj_subst
  refine srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_)
  vrunRSNJ FatKj_subst
  exact jR (H6 y _ (by assumption)) rfl rfl

/-- Block 4 (if.then): `p++` past the backslash (the guard decided from 0 ≤ p; its probe reads name[p]), then block 5 at
  p + 1. -/
theorem k4R (ln : BitVec 32) (p : Int) (h0 : 0 ≤ p) (hp1 : p + 1 < (Ln : Int)) (H5 : SRK R name 5 ln (p + 1)) :
    SRK R name 4 ln p := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 4 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  exact jR (H5 _ (by assumption)) rfl rfl

/-- Block 3 (land.lhs.true): name[p + 1] loaded (so p + 1 < Ln), a NEGATED test, split: block 4 or block 5. -/
theorem k3R (ln : BitVec 32) (p : Int) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H4 : p + 1 < (Ln : Int) → SRK R name 4 ln p) (H5 : SRK R name 5 ln p) : SRK R name 3 ln p := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 3 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  all_goals first
    | exact jR (H4 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H5 _ (by assumption)) rfl rfl

/-- Block 2 (for.body): name[p] loaded, a data test (`== '\\'`, a constant), split: block 3 or block 5. -/
theorem k2R (ln : BitVec 32) (p : Int) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H3 : SRK R name 3 ln p) (H5 : SRK R name 5 ln p) : SRK R name 2 ln p := by
  intro σ hσ
  refine goR 2 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  all_goals first
    | exact jR (H3 _ (by assumption)) rfl rfl
    | exact jR (H5 _ (by assumption)) rfl rfl

/-- Block 1 (for.cond): name[p] loaded (so p < Ln), a NEGATED test (`*p != 0`), split: block 2 or block 7. -/
theorem k1B (ln : BitVec 32) (p : Int) (h0 : 0 ≤ p) (hpL : p ≤ (Ln : Int))
    (H2 : p < (Ln : Int) → SRK R name 2 ln p) (H7 : p < (Ln : Int) → SRK R name 7 ln p) : SRK R name 1 ln p := by
  intro σ hσ
  refine goR 1 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  all_goals first
    | exact jR (H2 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H7 (by omega) _ (by assumption)) rfl rfl

/-- The loop at block 1, for every len, by strong induction on (Ln − p).toNat: a pass loads name[p] (p < Ln) and returns
  through blocks 5 and 6 at p' + 1, with p' = p, or p' = p + 1 < Ln after block 4. No walking here: the block lemmas are
  assembled in term mode. -/
theorem k1R :
    ∀ (m : Nat) (ln : BitVec 32) (p : Int), m = ((Ln : Int) - p).toNat → 0 ≤ p → p ≤ (Ln : Int) →
      SRK R name 1 ln p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ln p hm h0 hpL
    have H5 : ∀ (ln' : BitVec 32) (p' : Int), p ≤ p' → p' < (Ln : Int) → SRK R name 5 ln' p' := fun ln' p' h1 h2 =>
      k5R R name Ln hf hLn ln' p' (fun ln'' =>
        k6R R name Ln hf hLn ln'' p' (by omega) h2 (ih _ (by omega) ln'' (p' + 1) rfl (by omega) (by omega)))
    exact k1B R name Ln hf hLn ln p h0 hpL
      (fun hlt => k2R R name Ln hf hLn ln p h0 hlt
        (k3R R name Ln hf hLn ln p h0 hlt
          (fun h1 => k4R R name Ln hf hLn ln p h0 h1 (H5 ln (p + 1) (by omega) h1))
          (H5 ln p (Int.le_refl p) hlt))
        (H5 ln p (Int.le_refl p) hlt))
      (fun hlt => k7R R name Ln hf hLn ln p h0 hlt)

/-- Block 0 (entry): len := 1, p := 0, then the loop. -/
theorem k0R (ln : BitVec 32) (p : Int) : SRK R name 0 ln p := by
  intro σ hσ
  refine goR 0 rfl rfl rfl ?_; vrunRSNJ FatKj_subst
  exact jR (k1R R name Ln hf hLn _ _ 0 rfl (Int.le_refl 0) (by omega) _ (by assumption)) rfl rfl

end

/-- **cares_count_cvj_srcInRange.** cares_count's closed cap-var instance (the VULNERABLE count) evaluates in-range atoms at every
    configuration of its ⟶₂ run, on every store in which name's region has length Ln ≤ 2⁶⁰. No cell value, no NoZ, no zero byte
    and no count bound is assumed: a count that overflows is a run stuck at a checked add. -/
theorem cares_count_cvj_srcInRange (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln)
    (hLn : Ln ≤ 2 ^ 60) : SrcInRange (eKj' name, σ) := by
  rw [eKj'_eq]
  exact jR (k0R σ.R name Ln hf hLn _ _ σ rfl) rfl rfl

end Brownfield.SRCKJ

#print axioms Brownfield.SRCKJ.k10R
#print axioms Brownfield.SRCKJ.k9R
#print axioms Brownfield.SRCKJ.k5R
#print axioms Brownfield.SRCKJ.k1B
#print axioms Brownfield.SRCKJ.k1R
#print axioms Brownfield.SRCKJ.k0R
#print axioms Brownfield.SRCKJ.cares_count_cvj_srcInRange
