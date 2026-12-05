/-
  [row 745 D6 stage 3, PREDICTIONS-HARDENED-UJ-2: DERIVED from SrcUv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) loop; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 8 poison statements are stepped with no hand step]
  STATUS-vir row 586 stage 3 (PREDICTIONS-SUDO-D6-SRC UR2, UR3): D6's cap-var closed instance `eUj'` evaluates in-range atoms at
  EVERY configuration of its ⟶₂ run (`SrcInRange`), on every store in which from's region has length Lf ≤ 2⁶⁰. Nothing else is
  assumed: no user_args region, no size bound, no Args, no cell value. The invariant 0 ≤ t ≤ o ≤ Lf (t: to's offset, o:
  from.addr's) holds at blocks 1 and 3 because every increment of t comes with one of o (blocks 12; 15 then 16), and o is bounded
  by from's loads' SUCCESS (`srcR_ldR`). One measure, (Lf − o).toNat, bounds BOTH loops: every outer pass loads from[o] at block 3
  and adds 1 to o at block 16. So no test is decided for a measure: the negated tests (blocks 1, 3, 5) are split by SrcRN's
  `inR_not_const`, and the data tests are split as constants. ONE block per declaration (the per-declaration heartbeat budget,
  RESULTS-STRLCPY-SRC); each block lemma takes its successors as hypotheses; the two loops assemble them in term mode. Jump
  states are read from T's term (the block map, PREDICTIONS-SUDO-D6-SRC). Every lemma holds on every σ with σ.R = R.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenUnescD6CvJ
import Brownfield.S2B.StepJ
import Mathlib.Util.CountHeartbeats

set_option Elab.async false

namespace Brownfield.SRCUJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.UJ
open Brownfield.SD (sD dRet)

/-- Block n's entry is in range from there on, on every store with region map R. -/
def SRUj (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (n : Nat) (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatUj (sD n sz kk sa ka t o r ua fr fl), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatUj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_unesc_packed_fixed_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatUj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatUj) := by hinr [Brownfield.SD.sD, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SD.sD, Brownfield.SU.bv]) : SrcInRange (.app FatUj a, σ) :=
  enterR k uj_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatUj)) = some (.const (.int 18)))
    (h : SrcInRange (((raiseT dRet).subst 0 v).subst 0 FatUj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatUj) := by hinr [Brownfield.SD.sD, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SD.sD, Brownfield.SU.bv]) : SrcInRange (.app FatUj a, σ) := by
  rw [← uj_default] at h
  exact enter_defaultR 18 uj_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatUj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.SD.sD, Brownfield.SU.bv]) :
    SrcInRange (.app FatUj a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (Lf : Nat) (hf : R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60)
  (sz kk sa : BitVec 64)
include hf hLf

/-- Block 18 (the default): the nullable `ret`, both arms (the flag is a constant: split). -/
theorem y18R (ka : BitVec 64) (t o r : Int) (fl : Bool) : SRUj R ua fr 18 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold dRet; vrunRSNJ FatUj_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatUj_subst])

/-- Blocks 11 and 14: `return NULL;` sets the flag, then block 18. -/
theorem y11R (ka : BitVec 64) (t o r : Int) (fl : Bool) : SRUj R ua fr 11 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 11 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (y18R R ua fr Lf hf hLf sz kk sa ka t o r true σ hσ) rfl rfl

theorem y14R (ka : BitVec 64) (t o r : Int) (fl : Bool) : SRUj R ua fr 14 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 14 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (y18R R ua fr Lf hf hLf sz kk sa ka t o r true σ hσ) rfl rfl

/-- Block 17 (for.end): `*--to = '\0'` at t − 1, its probe at t − 2 only when t ≠ 1 (the guard is decided per case, as d17),
  retval := 0, the flag cleared, then block 18. -/
theorem y17R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) :
    SRUj R ua fr 17 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 17 rfl rfl rfl ?_
  by_cases ht1 : t = 1
  · subst ht1; vrunRSNJ FatUj_subst
    exact jR (y18R R ua fr Lf hf hLf sz kk sa ka _ o 0 false _ (by assumption)) rfl rfl
  · vrunRSNJ FatUj_subst
    exact jR (y18R R ua fr Lf hf hLf sz kk sa ka _ o 0 false _ (by assumption)) rfl rfl

/-- Block 16 (for.inc): k.addr − 1 and `from++` over the argument's NUL (its probe reads from[o]), back to block 1 at o + 1. -/
theorem y16R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ 2 ^ 60)
    (H1 : ∀ ka' : BitVec 64, SRUj R ua fr 1 sz kk sa ka' t (o + 1) r fl) : SRUj R ua fr 16 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 16 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (H1 _ _ (by assumption)) rfl rfl

/-- Block 15 (if.end34): `*to++ = ' '` at t (its probe reads user_args[t]), then block 16 at t + 1. -/
theorem y15R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)
    (H16 : SRUj R ua fr 16 sz kk sa ka (t + 1) o r fl) : SRUj R ua fr 15 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 15 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (H16 _ (by assumption)) rfl rfl

/-- Block 13 (while.end): the second room check, split: NULL (14) or block 15. -/
theorem y13R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)
    (H15 : SRUj R ua fr 15 sz kk sa ka t o r fl) : SRUj R ua fr 13 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 13 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (y14R R ua fr Lf hf hLf sz kk sa ka t o r fl _ (by assumption)) rfl rfl
    | exact jR (H15 _ (by assumption)) rfl rfl

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- Block 12 (if.end24): `*to++ = *from++` (from[o] loaded, so o < Lf; its probes read from[o] and user_args[t]), back to block 3
  at (t + 1, o + 1). -/
theorem y12R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H3 : o < Lf → SRUj R ua fr 3 sz kk sa ka (t + 1) (o + 1) r fl) : SRUj R ua fr 12 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 12 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (H3 (by omega) _ (by assumption)) rfl rfl

/-- Block 10 (if.end): the first room check, split: NULL (11) or the copy (12). -/
theorem y10R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H3 : o < Lf → SRUj R ua fr 3 sz kk sa ka (t + 1) (o + 1) r fl) : SRUj R ua fr 10 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 10 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (y11R R ua fr Lf hf hLf sz kk sa ka t o r fl _ (by assumption)) rfl rfl
    | exact jR (y12R R ua fr Lf hf hLf sz kk sa ka t o r fl h0 hto hoL H3 _ (by assumption)) rfl rfl

/-- Block 9 (if.then): `from++` past the backslash (its probe reads from[o]), then block 10 at o + 1. -/
theorem y9R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H10 : SRUj R ua fr 10 sz kk sa ka t (o + 1) r fl) : SRUj R ua fr 9 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 9 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (H10 _ (by assumption)) rfl rfl

/-- Block 8 (land.lhs.true16): from[o + 1] loaded (so o + 1 < Lf), a data test, split: block 10 or block 9. -/
theorem y8R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H10 : SRUj R ua fr 10 sz kk sa ka t o r fl) (H9 : o + 1 < Lf → SRUj R ua fr 9 sz kk sa ka t o r fl) :
    SRUj R ua fr 8 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (H10 _ (by assumption)) rfl rfl
    | exact jR (H9 (by omega) _ (by assumption)) rfl rfl

/-- Block 7 (lor.lhs.false): from[o + 1] loaded, a data test, split: block 8 or block 9. -/
theorem y7R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H8 : SRUj R ua fr 8 sz kk sa ka t o r fl) (H9 : o + 1 < Lf → SRUj R ua fr 9 sz kk sa ka t o r fl) :
    SRUj R ua fr 7 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 7 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (H8 _ (by assumption)) rfl rfl
    | exact jR (H9 (by omega) _ (by assumption)) rfl rfl

/-- Block 6 (land.lhs.true7): from[o + 1] loaded, a data test, split: block 10 or block 7. -/
theorem y6R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H10 : SRUj R ua fr 10 sz kk sa ka t o r fl) (H7 : SRUj R ua fr 7 sz kk sa ka t o r fl) :
    SRUj R ua fr 6 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 6 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (H10 _ (by assumption)) rfl rfl
    | exact jR (H7 _ (by assumption)) rfl rfl

/-- Block 5 (land.lhs.true): from[o + 1] loaded, a NEGATED test (split by `inR_not_const`): block 6 or block 10. -/
theorem y5R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H6 : SRUj R ua fr 6 sz kk sa ka t o r fl) (H10 : SRUj R ua fr 10 sz kk sa ka t o r fl) :
    SRUj R ua fr 5 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 5 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (H6 _ (by assumption)) rfl rfl
    | exact jR (H10 _ (by assumption)) rfl rfl

/-- Block 4 (while.body): from[o] loaded, a data test (`*from == '\\'`), split: block 5 or block 10. -/
theorem y4R (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H5 : SRUj R ua fr 5 sz kk sa ka t o r fl) (H10 : SRUj R ua fr 10 sz kk sa ka t o r fl) :
    SRUj R ua fr 4 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 4 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (H5 _ (by assumption)) rfl rfl
    | exact jR (H10 _ (by assumption)) rfl rfl

/-- Block 3 (while.cond): from[o] loaded (so o < Lf), a NEGATED test (`*from != 0`), split: block 4 or block 13. -/
theorem y3B (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H4 : o < Lf → SRUj R ua fr 4 sz kk sa ka t o r fl) (H13 : o < Lf → SRUj R ua fr 13 sz kk sa ka t o r fl) :
    SRUj R ua fr 3 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 3 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (H4 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H13 (by omega) _ (by assumption)) rfl rfl

/-- The INNER loop at block 3, by strong induction on (Lf − o).toNat. Its exit (block 13) is the hypothesis H13, for o at or past
  o₀. No walking here: the block lemmas are assembled in term mode. -/
theorem y3R (ka : BitVec 64) (r : Int) (fl : Bool) (o₀ : Int)
    (H13 : ∀ t o : Int, 0 ≤ t → t ≤ o → o₀ ≤ o → o < Lf → SRUj R ua fr 13 sz kk sa ka t o r fl) :
    ∀ (m : Nat) (t o : Int), m = (Lf - o).toNat → 0 ≤ t → t ≤ o → o₀ ≤ o → o ≤ Lf →
      SRUj R ua fr 3 sz kk sa ka t o r fl := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o hm h0 hto ho₀ hoL
    have H10 : ∀ o' : Int, o ≤ o' → o' ≤ Lf → SRUj R ua fr 10 sz kk sa ka t o' r fl := fun o' h1 h2 =>
      y10R R ua fr Lf hf hLf sz kk sa ka t o' r fl h0 (by omega) h2
        (fun hlt => ih _ (by omega) (t + 1) (o' + 1) rfl (by omega) (by omega) (by omega) (by omega))
    have H9 : o + 1 < Lf → SRUj R ua fr 9 sz kk sa ka t o r fl := fun h =>
      y9R R ua fr Lf hf hLf sz kk sa ka t o r fl (by omega) hoL (H10 (o + 1) (by omega) (by omega))
    have H8 := y8R R ua fr Lf hf hLf sz kk sa ka t o r fl (by omega) hoL (H10 o (Int.le_refl o) hoL) H9
    have H7 := y7R R ua fr Lf hf hLf sz kk sa ka t o r fl (by omega) hoL H8 H9
    have H6 := y6R R ua fr Lf hf hLf sz kk sa ka t o r fl (by omega) hoL (H10 o (Int.le_refl o) hoL) H7
    have H5 := y5R R ua fr Lf hf hLf sz kk sa ka t o r fl (by omega) hoL H6 (H10 o (Int.le_refl o) hoL)
    exact y3B R ua fr Lf hf hLf sz kk sa ka t o r fl (by omega) hoL
      (fun _ => y4R R ua fr Lf hf hLf sz kk sa ka t o r fl (by omega) hoL H5 (H10 o (Int.le_refl o) hoL))
      (fun hlt => H13 t o h0 hto ho₀ hlt)

/-- Block 2 (for.body): straight to block 3. -/
theorem y2R (ka : BitVec 64) (t o r : Int) (fl : Bool) (H3 : SRUj R ua fr 3 sz kk sa ka t o r fl) :
    SRUj R ua fr 2 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 2 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (H3 _ (by assumption)) rfl rfl

/-- Block 1 (for.cond): `k.addr == 0`, a NEGATED test, split (no measure needs it): block 2 or block 17. -/
theorem y1B (ka : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H2 : SRUj R ua fr 2 sz kk sa ka t o r fl) : SRUj R ua fr 1 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 1 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  all_goals first
    | exact jR (H2 _ (by assumption)) rfl rfl
    | exact jR (y17R R ua fr Lf hf hLf sz kk sa ka t o r fl h0 (by omega) _ (by assumption)) rfl rfl

/-- The OUTER loop at block 1, by strong induction on (Lf − o).toNat, for every k.addr: a pass loads from[o] at block 3 (o < Lf)
  and returns through blocks 13, 15 and 16 at o' + 1 for some o' ≥ o. No walking here. -/
theorem y1R (r : Int) (fl : Bool) :
    ∀ (m : Nat) (ka : BitVec 64) (t o : Int), m = (Lf - o).toNat → 0 ≤ t → t ≤ o → o ≤ Lf →
      SRUj R ua fr 1 sz kk sa ka t o r fl := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ka t o hm h0 hto hoL
    have H13 : ∀ t' o' : Int, 0 ≤ t' → t' ≤ o' → o ≤ o' → o' < Lf → SRUj R ua fr 13 sz kk sa ka t' o' r fl :=
      fun t' o' h0' hto' ho' hlt =>
        y13R R ua fr Lf hf hLf sz kk sa ka t' o' r fl h0' (by omega)
          (y15R R ua fr Lf hf hLf sz kk sa ka t' o' r fl h0' (by omega)
            (y16R R ua fr Lf hf hLf sz kk sa ka (t' + 1) o' r fl (by omega) (by omega)
              (fun ka' => ih _ (by omega) ka' (t' + 1) (o' + 1) rfl (by omega) (by omega) (by omega))))
    exact y1B R ua fr Lf hf hLf sz kk sa ka t o r fl h0 hto hoL
      (y2R R ua fr Lf hf hLf sz kk sa ka t o r fl
        (y3R R ua fr Lf hf hLf sz kk sa ka r fl o H13 _ t o rfl h0 hto (Int.le_refl o) hoL))

/-- Block 0 (entry): size.addr := size, k.addr := k, every offset 0, then the outer loop. -/
theorem y0R (ka : BitVec 64) (t o r : Int) (fl : Bool) : SRUj R ua fr 0 sz kk sa ka t o r fl := by
  intro σ hσ
  refine goR 0 rfl rfl rfl ?_; vrunRSNJ FatUj_subst
  exact jR (y1R R ua fr Lf hf hLf sz kk sz 0 false _ kk 0 0 rfl (Int.le_refl 0) (Int.le_refl 0) (by omega) _
    (by assumption)) rfl rfl

end

/-- **unesc_cvj_srcInRange.** D6's closed cap-var instance evaluates in-range atoms at every configuration of its ⟶₂ run, on every
    store in which from's region has length Lf ≤ 2⁶⁰. No fact about user_args's region, no size bound and no cell value is
    assumed. -/
theorem unesc_cvj_srcInRange (ua fr size k : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
    SrcInRange (eUj' ua size fr k, σ) := by
  rw [eUj'_eq]
  vrunRSNJ FatUj_subst
  exact jR (y0R σ.R ua fr Lf hf hLf _ _ _ _ _ _ _ _ σ rfl) rfl rfl

end Brownfield.SRCUJ

#print axioms Brownfield.SRCUJ.y18R
#print axioms Brownfield.SRCUJ.y17R
#print axioms Brownfield.SRCUJ.y12R
#print axioms Brownfield.SRCUJ.y3B
#print axioms Brownfield.SRCUJ.y3R
#print axioms Brownfield.SRCUJ.y1R
#print axioms Brownfield.SRCUJ.unesc_cvj_srcInRange
