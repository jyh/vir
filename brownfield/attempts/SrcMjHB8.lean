/-
  [row 745 m2 stages 1-3, PREDICTIONS-HARDENED-MJ-1: DERIVED from SrcMv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 8 poison statements are stepped with no hand step]
  STATUS-vir row 600 stage 3 (PREDICTIONS-M2-SRC MR1-MR3): m2's cap-var closed instance `eMj'` evaluates in-range atoms at EVERY
  configuration of its ⟶₂ run (`SrcInRange`), on every store in which from's region has length Lf ≤ 2⁶⁰. Nothing else is assumed:
  no user_args region, no Lu, no zero byte, no size bound, no cell value. The invariant 0 ≤ t ≤ o ≤ Lf (t: to's offset, o:
  from.addr's) holds at block 1 because block 8 is the only increment of t and it increments o too; o is bounded by from's loads'
  SUCCESS (`srcR_ldR`). ONE loop and ONE measure, (Lf − o).toNat: every pass loads from[o] at block 1 and comes back only through
  block 8 at o′ + 1 with o′ ≥ o. The negated tests (blocks 1, 3) are split by SrcRN's `inR_not_const`, the data tests (2, 4, 5, 6)
  as constants, and the movechk guards are decided from context. ONE block per declaration; the loop assembles them in term mode.
  Jump states are read from T's term (tools/block_map.py, PREDICTIONS-M2-SRC). Every lemma holds on every σ with σ.R = R.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenUnescM2CvJ
import Brownfield.S2B.StepJ
import Mathlib.Util.CountHeartbeats

set_option Elab.async false

namespace Brownfield.SRCMJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.MJ
open Brownfield.SM (sM)

/-- Block n's entry is in range from there on, on every store with region map R. -/
def SRMj (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (n : Nat) (sz sa : BitVec 64) (t o : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatMj (sM n sz sa t o ua fr), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatMj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_unesc_m2_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatMj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatMj) := by hinr [Brownfield.SM.sM, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SM.sM, Brownfield.SU.bv]) : SrcInRange (.app FatMj a, σ) :=
  enterR k mj_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatMj)) = some (.const (.int 9)))
    (h : SrcInRange (((raiseT mjRet).subst 0 v).subst 0 FatMj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatMj) := by hinr [Brownfield.SM.sM, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SM.sM, Brownfield.SU.bv]) : SrcInRange (.app FatMj a, σ) := by
  rw [← mj_default] at h
  exact enter_defaultR 9 mj_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatMj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.SM.sM, Brownfield.SU.bv]) :
    SrcInRange (.app FatMj a, σ) :=
  jumpR h ha ha' hA

/-- The default's TAIL after its first store (fix F1 of bf-328): the second guard and `*--to = '\0'` at t with its probe. Spliced
  VERBATIM from mjRet's text by tools/splice_m2_tail.py; its only free index is the state (LIVE = [4]). -/
def mjTl : Code := (.ite (.prim .eq [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 4))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))]) (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.var 4)))))))) (.letOp .store [(.var 0), (.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 5))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0)))))) (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.var 4)))))))) (.letOp .load [(.var 0), (.prim .sub [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 5))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 1))])] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.var 6)))))))) (.letOp .store [(.var 0), (.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 7))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0)))))))))

section
variable (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (Lf : Nat) (hf : R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60)
  (sz sa : BitVec 64)
include hf hLf

/-- The default's `t ≠ 0` arm, part 2 of 2 (fix F1 of bf-328): the tail `mjTl` (the second guard, `*--to = '\0'` at t, its
  probe at t − 1), then the `ret`. The four bindings before the cut are substituted in front of the state; the tail reads none. -/
theorem y9t (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) (σ : Store) (hσ : σ.R = R) (n : Int) :
    SrcInRange (((((((raiseT mjTl).subst 0 (.const (.cap ua) : Atom₂)).subst 0 (.const (.cap ua) : Atom₂)).subst 0
      (.const (.int n) : Atom₂)).subst 0 (.const (.cap ua) : Atom₂)).subst 0 (sM 9 sz sa t o ua fr)).subst 0 FatMj, σ) := by
  simp only [mjTl, Brownfield.SM.sM, Brownfield.SU.bv]
  vrunRSNJ FatMj_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatMj_subst])

/-- Block 9 (the default, while.end): `*to++ = ' '` at t (its probe reads user_args[t]), `*--to = '\0'` at t (its probe at
  t − 1 only when t ≠ 0: decided per case, as w9), then the `ret`. The `t ≠ 0` arm is CUT after its first store and bridged to
  y9t: its ten steps cross the per-declaration heartbeat budget (bf-328; probe bf-330: nine steps fit, the tenth does not). -/
theorem y9R (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) : SRMj R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mjRet
  by_cases ht0 : t = 0
  · subst ht0; vrunRSNJ FatMj_subst
    all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatMj_subst])
  · (try vnorm FatMj_subst)
    iterate 5 (vstepRSN; (try vnorm FatMj_subst))
    rename_i n σ' hσ'
    have h := y9t R ua fr Lf hf hLf sz sa t o h0 htL ht0 σ' hσ' n
    simp only [mjTl, Brownfield.SM.sM, Brownfield.SU.bv, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL,
      Const.ofL1, Function.update_self, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatMj_subst] at h
    exact h

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- Block 8 (if.end): `*to++ = *from++` (from[o] loaded, so o < Lf; its probes read from[o] and user_args[t]), back to block 1
  at (t + 1, o + 1). -/
theorem y8R (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMj R ua fr 1 sz sa (t + 1) (o + 1)) : SRMj R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  exact jR (H1 (by omega) _ (by assumption)) rfl rfl

/-- Block 7 (if.then): `from++` past the backslash (its probe reads from[o]), then block 8 at o + 1. -/
theorem y7R (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf) (H8 : SRMj R ua fr 8 sz sa t (o + 1)) :
    SRMj R ua fr 7 sz sa t o := by
  intro σ hσ
  refine goR 7 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  exact jR (H8 _ (by assumption)) rfl rfl

/-- Block 6 (land.lhs.true15): from[o + 1] loaded (so o + 1 < Lf), a data test, split: block 8 or block 7. -/
theorem y6R (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H8 : SRMj R ua fr 8 sz sa t o) (H7 : o + 1 < Lf → SRMj R ua fr 7 sz sa t o) : SRMj R ua fr 6 sz sa t o := by
  intro σ hσ
  refine goR 6 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  all_goals first
    | exact jR (H8 _ (by assumption)) rfl rfl
    | exact jR (H7 (by omega) _ (by assumption)) rfl rfl

/-- Block 5 (lor.lhs.false): from[o + 1] loaded, a data test, split: block 6 or block 7. -/
theorem y5R (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H6 : SRMj R ua fr 6 sz sa t o) (H7 : o + 1 < Lf → SRMj R ua fr 7 sz sa t o) : SRMj R ua fr 5 sz sa t o := by
  intro σ hσ
  refine goR 5 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  all_goals first
    | exact jR (H6 _ (by assumption)) rfl rfl
    | exact jR (H7 (by omega) _ (by assumption)) rfl rfl

/-- Block 4 (land.lhs.true6): from[o + 1] loaded, a data test, split: block 8 or block 5. -/
theorem y4R (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H8 : SRMj R ua fr 8 sz sa t o) (H5 : SRMj R ua fr 5 sz sa t o) : SRMj R ua fr 4 sz sa t o := by
  intro σ hσ
  refine goR 4 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  all_goals first
    | exact jR (H8 _ (by assumption)) rfl rfl
    | exact jR (H5 _ (by assumption)) rfl rfl

/-- Block 3 (land.lhs.true): from[o + 1] loaded, a NEGATED test (split by `inR_not_const`): block 4 or block 8. -/
theorem y3R (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H4 : SRMj R ua fr 4 sz sa t o) (H8 : SRMj R ua fr 8 sz sa t o) : SRMj R ua fr 3 sz sa t o := by
  intro σ hσ
  refine goR 3 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  all_goals first
    | exact jR (H4 _ (by assumption)) rfl rfl
    | exact jR (H8 _ (by assumption)) rfl rfl

/-- Block 2 (while.body): from[o] loaded, a data test (`from[0] == '\\'`), split: block 3 or block 8. -/
theorem y2R (t o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lf)
    (H3 : SRMj R ua fr 3 sz sa t o) (H8 : SRMj R ua fr 8 sz sa t o) : SRMj R ua fr 2 sz sa t o := by
  intro σ hσ
  refine goR 2 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  all_goals first
    | exact jR (H3 _ (by assumption)) rfl rfl
    | exact jR (H8 _ (by assumption)) rfl rfl

/-- Block 1 (while.cond): from[o] loaded (so o < Lf), a NEGATED test (`*from != 0`), split: block 2 or the default. -/
theorem y1B (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H2 : o < Lf → SRMj R ua fr 2 sz sa t o) : SRMj R ua fr 1 sz sa t o := by
  intro σ hσ
  refine goR 1 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  all_goals first
    | exact jR (H2 (by omega) _ (by assumption)) rfl rfl
    | exact jR (y9R R ua fr Lf hf hLf sz sa t o h0 (by omega) _ (by assumption)) rfl rfl

/-- The loop at block 1, by strong induction on (Lf − o).toNat: a pass loads from[o] at block 1 (o < Lf) and returns only
  through block 8 at o′ + 1 for some o′ ≥ o. No walking here: the block lemmas are assembled in term mode. -/
theorem y1R :
    ∀ (m : Nat) (t o : Int), m = (Lf - o).toNat → 0 ≤ t → t ≤ o → o ≤ Lf → SRMj R ua fr 1 sz sa t o := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o hm h0 hto hoL
    have H8 : ∀ o' : Int, o ≤ o' → o' ≤ Lf → SRMj R ua fr 8 sz sa t o' := fun o' h1 h2 =>
      y8R R ua fr Lf hf hLf sz sa t o' h0 (by omega) h2
        (fun hlt => ih _ (by omega) (t + 1) (o' + 1) rfl (by omega) (by omega) (by omega))
    have H7 : o + 1 < Lf → SRMj R ua fr 7 sz sa t o := fun h =>
      y7R R ua fr Lf hf hLf sz sa t o (by omega) hoL (H8 (o + 1) (by omega) (by omega))
    have H6 := y6R R ua fr Lf hf hLf sz sa t o (by omega) hoL (H8 o (Int.le_refl o) hoL) H7
    have H5 := y5R R ua fr Lf hf hLf sz sa t o (by omega) hoL H6 H7
    have H4 := y4R R ua fr Lf hf hLf sz sa t o (by omega) hoL (H8 o (Int.le_refl o) hoL) H5
    have H3 := y3R R ua fr Lf hf hLf sz sa t o (by omega) hoL H4 (H8 o (Int.le_refl o) hoL)
    have H2 := y2R R ua fr Lf hf hLf sz sa t o (by omega) hoL H3 (H8 o (Int.le_refl o) hoL)
    exact y1B R ua fr Lf hf hLf sz sa t o h0 hto hoL (fun _ => H2)

/-- Block 0 (entry): size.addr := size, to := user_args (offset 0), from.addr := from (offset 0), then the loop. -/
theorem y0R (t o : Int) : SRMj R ua fr 0 sz sa t o := by
  intro σ hσ
  refine goR 0 rfl rfl rfl ?_; vrunRSNJ FatMj_subst
  exact jR (y1R R ua fr Lf hf hLf sz sz _ 0 0 rfl (Int.le_refl 0) (Int.le_refl 0) (by omega) _ (by assumption)) rfl rfl

end

/-- **unesc_m2_cvj_srcInRange.** m2's closed cap-var instance evaluates in-range atoms at every configuration of its ⟶₂ run, on
    every store in which from's region has length Lf ≤ 2⁶⁰. No fact about user_args's region, no zero byte, no size bound and no
    cell value is assumed. -/
theorem unesc_m2_cvj_srcInRange (ua fr size : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
    SrcInRange (eMj' ua size fr, σ) := by
  rw [eMj'_eq]
  vrunRSNJ FatMj_subst
  exact jR (y0R σ.R ua fr Lf hf hLf _ _ _ _ σ rfl) rfl rfl

end Brownfield.SRCMJ

#print axioms Brownfield.SRCMJ.y9R
#print axioms Brownfield.SRCMJ.y8R
#print axioms Brownfield.SRCMJ.y1B
#print axioms Brownfield.SRCMJ.y1R
#print axioms Brownfield.SRCMJ.unesc_m2_cvj_srcInRange
