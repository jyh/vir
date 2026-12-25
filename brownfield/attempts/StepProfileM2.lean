/- A MEASUREMENT (tools/mk_step_profile.py, PREDICTIONS-STEP-PROFILE): heartbeats per cut, elaboration only. Not of record. -/
/-
  STATUS-vir row 600 stage 3 (PREDICTIONS-M2-SRC MR1-MR3): m2's cap-var closed instance `eMv'` evaluates in-range atoms at EVERY
  configuration of its ⟶₂ run (`SrcInRange`), on every store in which from's region has length Lf ≤ 2⁶⁰. Nothing else is assumed:
  no user_args region, no Lu, no zero byte, no size bound, no cell value. The invariant 0 ≤ t ≤ o ≤ Lf (t: to's offset, o:
  from.addr's) holds at block 1 because block 8 is the only increment of t and it increments o too; o is bounded by from's loads'
  SUCCESS (`srcR_ldR`). ONE loop and ONE measure, (Lf − o).toNat: every pass loads from[o] at block 1 and comes back only through
  block 8 at o′ + 1 with o′ ≥ o. The negated tests (blocks 1, 3) are split by SrcRN's `inR_not_const`, the data tests (2, 4, 5, 6)
  as constants, and the movechk guards are decided from context. ONE block per declaration; the loop assembles them in term mode.
  Jump states are read from T's term (tools/block_map.py, PREDICTIONS-M2-SRC). Every lemma holds on every σ with σ.R = R.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenUnescM2Cv
import Mathlib.Util.CountHeartbeats

set_option Elab.async false
set_option debug.skipKernelTC true

namespace Brownfield.SRCM
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.MV
open Brownfield.SM (sM)

/-- Block n's entry is in range from there on, on every store with region map R. -/
def SRMv (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (n : Nat) (sz sa : BitVec 64) (t o : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatMv (sM n sz sa t o ua fr), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatMv)) = some (.const (.int k)))
    (hb : (splitN 64 tl_unesc_m2_mcv_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatMv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatMv) := by hinr [Brownfield.SM.sM, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SM.sM, Brownfield.SU.bv]) : SrcInRange (.app FatMv a, σ) :=
  enterR k mv_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatMv)) = some (.const (.int 9)))
    (h : SrcInRange (((raiseT mvRet).subst 0 v).subst 0 FatMv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatMv) := by hinr [Brownfield.SM.sM, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SM.sM, Brownfield.SU.bv]) : SrcInRange (.app FatMv a, σ) := by
  rw [← mv_default] at h
  exact enter_defaultR 9 mv_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatMv a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.SM.sM, Brownfield.SU.bv]) :
    SrcInRange (.app FatMv a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (ua fr : Int) (Lf : Nat) (hf : R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60)
  (sz sa : BitVec 64)
include hf hLf

#count_heartbeats in
theorem e0 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e1 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e2 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e3 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e4 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e5 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e6 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e7 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e8 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e9 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem e10 (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem efull (t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold mvRet
  vrunRSN FatMv_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatMv_subst])

#count_heartbeats in
theorem d0 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d1 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d2 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d3 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d4 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d5 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d6 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d7 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d8 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d9 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d10 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d11 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem d12 (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; (try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  any_goals (vstepRSN; try vnorm FatMv_subst)
  all_goals sorry

#count_heartbeats in
theorem dfull (t o : Int) (h0 : 0 ≤ t) (hto : t ≤ o) (hoL : o ≤ Lf)
    (H1 : o < Lf → SRMv R ua fr 1 sz sa (t + 1) (o + 1)) : SRMv R ua fr 8 sz sa t o := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; vrunRSN FatMv_subst
  exact jR (H1 (by omega) _ (by assumption)) rfl rfl

end

end Brownfield.SRCM
