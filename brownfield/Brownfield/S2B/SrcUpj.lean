/-
  [row 745 p1 stages 1-3, PREDICTIONS-HARDENED-UPJ-1: DERIVED from SrcUp.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 7 poison statements are stepped with no hand step; one disclosed budget on y9R]
  STATUS-vir row 705 stage 3 (PREDICTIONS-SUDO-P1-SRC PR2, PR3): p1's cap-var closed instance `eUpj'` (sudo 1.9.5p1's VULNERABLE
  unescape loop) evaluates in-range atoms at EVERY configuration of its ⟶₂ run (`SrcInRange`), on every store in which from's
  region has length Lf ≤ 2⁶⁰. Nothing else is assumed: no user_args region, no size bound, no cell value, and NOT the domain of
  row 704 (no NoBug): the bug's path advances t and o together, as every other path does. The invariant 0 ≤ t ≤ o ≤ Lf (t: to's
  offset, o: from.addr's) holds at blocks 1 and 3 because every increment of t comes with one of o (block 9; block 10 then 11),
  and o is bounded by from's loads' SUCCESS (`srcR_ldR`). One measure, (Lf − o).toNat, bounds BOTH loops: every outer pass loads
  from[o] at block 3 and adds 1 to o at block 11. The negated tests (blocks 1 and 3) are split by SrcRN's `inR_not_const`, and the
  data tests (blocks 4–7) as constants. ONE block per declaration; each block lemma takes its successors as hypotheses; the two
  loops assemble them in term mode. Jump states are read from T's term (tools/block_map.py, PREDICTIONS-SUDO-P1-SRC). D6's SrcUv
  (row 586) is the template: p1's block 9 is D6's copy block (12), its blocks 10 and 11 are D6's 15 and 16, and its default 12 is
  D6's 17 and 18 in one block; D6's two room checks (10, 13) and its NULL returns (11, 14) have no counterpart in p1.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenUnescD6P1CvJV
import Brownfield.S2B.StepJ

namespace Brownfield.SRCPJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.UPJ
open Brownfield.SP1 (sP)

/-- Block n's entry is in range from there on, on every store with region map R. -/
def SRUpj (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (n : Nat) (sz kk sa ka : BitVec 64) (t o : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatUpj (sP n sz kk sa ka t o ua fr), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatUpj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_unesc_packed_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatUpj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatUpj) := by hinr [Brownfield.SP1.sP, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SP1.sP, Brownfield.SU.bv]) : SrcInRange (.app FatUpj a, σ) :=
  enterR k upj_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatUpj)) = some (.const (.int 12)))
    (h : SrcInRange (((raiseT upjRet).subst 0 v).subst 0 FatUpj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatUpj) := by hinr [Brownfield.SP1.sP, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SP1.sP, Brownfield.SU.bv]) : SrcInRange (.app FatUpj a, σ) := by
  rw [← upj_default] at h
  exact enter_defaultR 12 upj_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatUpj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.SP1.sP, Brownfield.SU.bv]) :
    SrcInRange (.app FatUpj a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (Lf : Nat) (hf : R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60)
  (sz kk sa : BitVec 64)
include hf hLf

/-- Block 12 (the default, for.end): `*--to = '\0'` at t − 1 (its probe at t − 2 only when t ≠ 1: the guard is decided per case,
  as d12V), then the `ret` of user_args, `pair (bool true) (int 0)`. -/
theorem y12R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) : SRUpj R ua fr 12 sz kk sa ka t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold upjRet
  by_cases ht1 : t = 1
  · subst ht1; vrunRSNJ FatUpj_subst
    all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatUpj_subst])
  · vrunRSNJ FatUpj_subst
    all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatUpj_subst])

/-- Block 11 (for.inc): k.addr − 1 and `from++` over the argument's NUL (its probe reads from[o]), back to block 1 at o + 1. -/
theorem y11R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ 2 ^ 60)
    (H1 : ∀ ka' : BitVec 64, SRUpj R ua fr 1 sz kk sa ka' t (o + 1)) : SRUpj R ua fr 11 sz kk sa ka t o := by
  intro σ hσ
  refine goR 11 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  exact jR (H1 _ _ (by assumption)) rfl rfl

/-- Block 10 (while.end): `*to++ = ' '` at t (its probe reads user_args[t]), then block 11 at t + 1. -/
theorem y10R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)
    (H11 : SRUpj R ua fr 11 sz kk sa ka (t + 1) o) : SRUpj R ua fr 10 sz kk sa ka t o := by
  intro σ hσ
  refine goR 10 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  exact jR (H11 _ (by assumption)) rfl rfl

-- row 745 (UPJ-1): a disclosed budget, measured need 203,091
set_option maxHeartbeats 400000 in
/-- Block 9 (if.end): `*to++ = *from++` (from[o] loaded, so o < Lf; its probes read from[o] and user_args[t]), back to block 3
  at (t + 1, o + 1). -/
theorem y9R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H3 : o < Lf → SRUpj R ua fr 3 sz kk sa ka (t + 1) (o + 1)) : SRUpj R ua fr 9 sz kk sa ka t o := by
  intro σ hσ
  refine goR 9 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  exact jR (H3 (by omega) _ (by assumption)) rfl rfl

/-- Block 8 (if.then): `from++` past the backslash (its probe reads from[o]), then block 9 at o + 1. -/
theorem y8R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H9 : SRUpj R ua fr 9 sz kk sa ka t (o + 1)) : SRUpj R ua fr 8 sz kk sa ka t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  exact jR (H9 _ (by assumption)) rfl rfl

/-- Block 7 (land.lhs.true11): from[o + 1] loaded (so o + 1 < Lf), a data test, split: block 9 or block 8. -/
theorem y7R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H9 : SRUpj R ua fr 9 sz kk sa ka t o) (H8 : o + 1 < Lf → SRUpj R ua fr 8 sz kk sa ka t o) :
    SRUpj R ua fr 7 sz kk sa ka t o := by
  intro σ hσ
  refine goR 7 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  all_goals first
    | exact jR (H9 _ (by assumption)) rfl rfl
    | exact jR (H8 (by omega) _ (by assumption)) rfl rfl

/-- Block 6 (lor.lhs.false): from[o + 1] loaded, a data test, split: block 7 or block 8. -/
theorem y6R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H7 : SRUpj R ua fr 7 sz kk sa ka t o) (H8 : o + 1 < Lf → SRUpj R ua fr 8 sz kk sa ka t o) :
    SRUpj R ua fr 6 sz kk sa ka t o := by
  intro σ hσ
  refine goR 6 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  all_goals first
    | exact jR (H7 _ (by assumption)) rfl rfl
    | exact jR (H8 (by omega) _ (by assumption)) rfl rfl

/-- Block 5 (land.lhs.true): from[o + 1] loaded, a data test, split: block 9 or block 6. -/
theorem y5R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H9 : SRUpj R ua fr 9 sz kk sa ka t o) (H6 : SRUpj R ua fr 6 sz kk sa ka t o) :
    SRUpj R ua fr 5 sz kk sa ka t o := by
  intro σ hσ
  refine goR 5 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  all_goals first
    | exact jR (H9 _ (by assumption)) rfl rfl
    | exact jR (H6 _ (by assumption)) rfl rfl

/-- Block 4 (while.body): from[o] loaded, a data test (`*from == '\\'`), split: block 5 or block 9. -/
theorem y4R (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H5 : SRUpj R ua fr 5 sz kk sa ka t o) (H9 : SRUpj R ua fr 9 sz kk sa ka t o) :
    SRUpj R ua fr 4 sz kk sa ka t o := by
  intro σ hσ
  refine goR 4 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  all_goals first
    | exact jR (H5 _ (by assumption)) rfl rfl
    | exact jR (H9 _ (by assumption)) rfl rfl

/-- Block 3 (while.cond): from[o] loaded (so o < Lf), a NEGATED test (`*from != 0`), split: block 4 or block 10. -/
theorem y3B (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H4 : o < Lf → SRUpj R ua fr 4 sz kk sa ka t o) (H10 : o < Lf → SRUpj R ua fr 10 sz kk sa ka t o) :
    SRUpj R ua fr 3 sz kk sa ka t o := by
  intro σ hσ
  refine goR 3 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  all_goals first
    | exact jR (H4 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H10 (by omega) _ (by assumption)) rfl rfl

/-- The INNER loop at block 3, by strong induction on (Lf − o).toNat. Its exit (block 10) is the hypothesis H10, for o at or past
  o₀. No walking here: the block lemmas are assembled in term mode. -/
theorem y3R (ka : BitVec 64) (o₀ : Int)
    (H10 : ∀ t o : Int, 0 ≤ t → t ≤ o → o₀ ≤ o → o < Lf → SRUpj R ua fr 10 sz kk sa ka t o) :
    ∀ (m : Nat) (t o : Int), m = (Lf - o).toNat → 0 ≤ t → t ≤ o → o₀ ≤ o → o ≤ Lf →
      SRUpj R ua fr 3 sz kk sa ka t o := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o hm h0 hto ho₀ hoL
    have H9 : ∀ o' : Int, o ≤ o' → o' ≤ Lf → SRUpj R ua fr 9 sz kk sa ka t o' := fun o' h1 h2 =>
      y9R R ua fr Lf hf hLf sz kk sa ka t o' h0 (by omega) h2
        (fun hlt => ih _ (by omega) (t + 1) (o' + 1) rfl (by omega) (by omega) (by omega) (by omega))
    have H8 : o + 1 < Lf → SRUpj R ua fr 8 sz kk sa ka t o := fun h =>
      y8R R ua fr Lf hf hLf sz kk sa ka t o (by omega) hoL (H9 (o + 1) (by omega) (by omega))
    have H7 := y7R R ua fr Lf hf hLf sz kk sa ka t o (by omega) hoL (H9 o (Int.le_refl o) hoL) H8
    have H6 := y6R R ua fr Lf hf hLf sz kk sa ka t o (by omega) hoL H7 H8
    have H5 := y5R R ua fr Lf hf hLf sz kk sa ka t o (by omega) hoL (H9 o (Int.le_refl o) hoL) H6
    exact y3B R ua fr Lf hf hLf sz kk sa ka t o (by omega) hoL
      (fun _ => y4R R ua fr Lf hf hLf sz kk sa ka t o (by omega) hoL H5 (H9 o (Int.le_refl o) hoL))
      (fun hlt => H10 t o h0 hto ho₀ hlt)

/-- Block 2 (for.body): straight to block 3. -/
theorem y2R (ka : BitVec 64) (t o : Int) (H3 : SRUpj R ua fr 3 sz kk sa ka t o) : SRUpj R ua fr 2 sz kk sa ka t o := by
  intro σ hσ
  refine goR 2 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  exact jR (H3 _ (by assumption)) rfl rfl

/-- Block 1 (for.cond): `k.addr == 0`, a NEGATED test, split (no measure needs it): block 2 or block 12. -/
theorem y1B (ka : BitVec 64) (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H2 : SRUpj R ua fr 2 sz kk sa ka t o) : SRUpj R ua fr 1 sz kk sa ka t o := by
  intro σ hσ
  refine goR 1 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  all_goals first
    | exact jR (H2 _ (by assumption)) rfl rfl
    | exact jR (y12R R ua fr Lf hf hLf sz kk sa ka t o h0 (by omega) _ (by assumption)) rfl rfl

/-- The OUTER loop at block 1, by strong induction on (Lf − o).toNat, for every k.addr: a pass loads from[o] at block 3 (o < Lf)
  and returns through blocks 10 and 11 at o' + 1 for some o' ≥ o. No walking here. -/
theorem y1R :
    ∀ (m : Nat) (ka : BitVec 64) (t o : Int), m = (Lf - o).toNat → 0 ≤ t → t ≤ o → o ≤ Lf →
      SRUpj R ua fr 1 sz kk sa ka t o := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ka t o hm h0 hto hoL
    have H10 : ∀ t' o' : Int, 0 ≤ t' → t' ≤ o' → o ≤ o' → o' < Lf → SRUpj R ua fr 10 sz kk sa ka t' o' :=
      fun t' o' h0' hto' ho' hlt =>
        y10R R ua fr Lf hf hLf sz kk sa ka t' o' h0' (by omega)
          (y11R R ua fr Lf hf hLf sz kk sa ka (t' + 1) o' (by omega) (by omega)
            (fun ka' => ih _ (by omega) ka' (t' + 1) (o' + 1) rfl (by omega) (by omega) (by omega)))
    exact y1B R ua fr Lf hf hLf sz kk sa ka t o h0 hto hoL
      (y2R R ua fr Lf hf hLf sz kk sa ka t o
        (y3R R ua fr Lf hf hLf sz kk sa ka o H10 _ t o rfl h0 hto (Int.le_refl o) hoL))

/-- Block 0 (entry): size.addr := size, k.addr := k, both offsets 0, then the outer loop. -/
theorem y0R (ka : BitVec 64) (t o : Int) : SRUpj R ua fr 0 sz kk sa ka t o := by
  intro σ hσ
  refine goR 0 rfl rfl rfl ?_; vrunRSNJ FatUpj_subst
  exact jR (y1R R ua fr Lf hf hLf sz kk sz _ kk 0 0 rfl (Int.le_refl 0) (Int.le_refl 0) (by omega) _
    (by assumption)) rfl rfl

end

/-- **unesc_p1_cvj_srcInRange.** p1's closed cap-var instance (the VULNERABLE loop) evaluates in-range atoms at every configuration
    of its ⟶₂ run, on every store in which from's region has length Lf ≤ 2⁶⁰. No fact about user_args's region, no size bound, no
    cell value and no domain fact is assumed. -/
theorem unesc_p1_cvj_srcInRange (ua fr size k : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf)
    (hLf : Lf ≤ 2 ^ 60) : SrcInRange (eUpj' ua size fr k, σ) := by
  rw [eUpj'_eq]
  vrunRSNJ FatUpj_subst
  exact jR (y0R σ.R ua fr Lf hf hLf _ _ _ _ _ _ σ rfl) rfl rfl

end Brownfield.SRCPJ

#print axioms Brownfield.SRCPJ.y12R
#print axioms Brownfield.SRCPJ.y9R
#print axioms Brownfield.SRCPJ.y3B
#print axioms Brownfield.SRCPJ.y3R
#print axioms Brownfield.SRCPJ.y1R
#print axioms Brownfield.SRCPJ.unesc_p1_cvj_srcInRange
