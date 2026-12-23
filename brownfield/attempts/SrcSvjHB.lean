/-
  [row 746 strlcpy stages 1-3, PREDICTIONS-HARDENED-LJ-1: DERIVED from SrcSv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) term; then by hand: `vrunRSJ`/`vrunRSBJ` (StepJS) for `vrunRS`/`vrunRSB`, so the poison statements are stepped with no hand step]
  STATUS-vir row 585 stage 3 (PREDICTIONS-STRLCPY-SRC SR2, SR3): strlcpy's cap-var closed instance `eSvj'` evaluates in-range atoms
  at EVERY configuration of its ⟶₂ run (`SrcInRange`), on every store whose src region has length Ls ≤ 2⁶⁰, when dsize as size_t is
  ≤ 2⁶⁰. GreenStrlcpyCvJ1/2's skeleton (the same blocks, hand-offs and inductions) over SrcRS's rules. The invariant drops NoZ,
  hnul and dst's contents: dst's offsets are bounded by the count, and src's by the loads' SUCCESS (`srcR_ldR`), which is the
  only bound the scan (blocks 12–14) has without a cell value. Every lemma holds on every σ with σ.R = R (a store keeps R).
-/
import Brownfield.S2B.SrcRS
import Brownfield.GreenStrlcpyCvJ2
import Brownfield.S2B.StepJ
import Mathlib.Util.CountHeartbeats

-- row 746 pre-pin MEASUREMENT (attempts only): StepJS inlined; proofs elaborated inside the counted command
set_option Elab.async false

namespace Brownfield
open VIRC VIRL1 VIRL2

macro "vstepRSJ" : tactic => `(tactic| first
  | vstepRS
  | refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) ?_ ?_
  | exact Brownfield.SR.srcR_ret (Brownfield.SR.inR_of_noPrim rfl))

syntax "vrunRSJ " ident : tactic
macro_rules
  | `(tactic| vrunRSJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSJ; try vnorm $h))))

macro "vstepRSBJ" : tactic => `(tactic| first
  | vstepRSB
  | refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) ?_ ?_
  | exact Brownfield.SR.srcR_ret (Brownfield.SR.inR_of_noPrim rfl))

syntax "vrunRSBJ " ident : tactic
macro_rules
  | `(tactic| vrunRSBJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSBJ; try vnorm $h))))

end Brownfield


namespace Brownfield.SRCSJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SVJ
open Brownfield.SL (sS bv slRet subNsw64)

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRSvj (R : Finmap (fun _ : Int => Nat)) (d s : Int) (k : Nat) (ds da nl : BitVec 64) (os o1 o2 : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatSvj (sS k ds da nl os o1 o2 d s), σ)

#count_heartbeats in
set_option maxHeartbeats 3000000 in
theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatSvj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_strlcpy_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatSvj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatSvj) := by hinr [Brownfield.SL.sS, Brownfield.SL.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SL.sS, Brownfield.SL.bv]) : SrcInRange (.app FatSvj a, σ) :=
  enterR k svj_chain ha hv hb hI hA h

#count_heartbeats in
set_option maxHeartbeats 3000000 in
theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatSvj)) = some (.const (.int 15)))
    (h : SrcInRange (((raiseT slRet).subst 0 v).subst 0 FatSvj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatSvj) := by hinr [Brownfield.SL.sS, Brownfield.SL.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.SL.sS, Brownfield.SL.bv]) : SrcInRange (.app FatSvj a, σ) := by
  rw [← svj_default] at h
  exact enter_defaultR 15 svj_chain ha hv rfl hI hA h

#count_heartbeats in
set_option maxHeartbeats 3000000 in
theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatSvj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.SL.sS, Brownfield.SL.bv]) :
    SrcInRange (.app FatSvj a, σ) :=
  jumpR h ha ha' hA

/-- What the copy loop hands block 8: the count's end (nleft = 0), or a copied zero (nleft ≠ 0, src's offset one past it). -/
def AtR8 (Ls : Nat) (ds nl : BitVec 64) (o : Int) : Prop :=
  (nl.toNat = 0 ∧ 0 ≤ o ∧ o ≤ Ls ∧ (o + 1 = ds.toNat ∨ (o = 0 ∧ ds.toNat = 0))) ∨ (nl.toNat ≠ 0 ∧ 1 ≤ o ∧ o ≤ Ls)

section
variable (R : Finmap (fun _ : Int => Nat)) (d s : Int) (Ls : Nat) (hs : R.lookup s = some Ls) (hLs : Ls ≤ 2 ^ 60)
include hs hLs

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- Block 15: `ofInt 64 (o − 0)`, then `sub nsw … 1`, which fits since 1 ≤ o ≤ Ls ≤ 2⁶⁰, then `ret`. -/
theorem y15R (ds da nl : BitVec 64) (o o2 : Int) (h1 : 1 ≤ o) (h2 : o ≤ Ls) : SRSvj R d s 15 ds da nl 0 o o2 := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold slRet; vrunRSJ FatSvj_subst
  refine srcR_mop (c := .bits .w64 (BitVec.ofInt 64 (o - 0) - BitVec.ofNat 64 1)) rfl ?_ (by hinr [Atom.InR₂]) ?_
  · rw [constsOf_two, Option.bind_some]; exact subNsw64 (by omega) (by omega)
  vnorm FatSvj_subst
  exact srcR_ret (by hinr [raiseA, FatSvj_subst])

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- The scan (blocks 12, 13, 14) by strong induction on (Ls − o).toNat: block 12's src load succeeds only below Ls. -/
theorem y12R (ds da nl : BitVec 64) (o2 : Int) :
    ∀ (m : Nat) (o : Int), m = (Ls - o).toNat → 0 ≤ o → o ≤ Ls → SRSvj R d s 12 ds da nl 0 o o2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro o hm ho hoL σ hσ
    refine goR 12 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    · refine goR 13 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
      refine jR (ih _ ?_ _ rfl (by omega) (by omega) _ (by assumption)) rfl rfl
      omega
    · refine goR 14 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
      exact jR (y15R R d s Ls hs hLs _ _ _ _ _ (by omega) (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- Block 8 on the copy loop's hand-off: nleft ≠ 0 goes to 15; nleft = 0 goes to 9, the NUL store (block 10) unless dsize = 0,
  then 11 and the scan. -/
theorem y8R (ds : BitVec 64) (hdsB : ds.toNat ≤ 2 ^ 60) :
    ∀ (nl : BitVec 64) (o : Int), AtR8 Ls ds nl o → SRSvj R d s 8 ds ds nl 0 o o := by
  intro nl o hA σ hσ
  refine goR 8 rfl rfl rfl ?_
  rcases hA with ⟨hn, ho, hoL, hod⟩ | ⟨hn, h1, h2⟩
  · vrunRSJ FatSvj_subst
    refine goR 9 rfl rfl rfl ?_
    rcases hod with hod | ⟨ho0, hd0⟩
    · vrunRSJ FatSvj_subst
      refine goR 10 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
      refine goR 11 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
      exact jR (y12R R d s Ls hs hLs _ _ _ _ _ _ rfl ho hoL _ (by assumption)) rfl rfl
    · vrunRSJ FatSvj_subst
      refine goR 11 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
      exact jR (y12R R d s Ls hs hLs _ _ _ _ _ _ rfl ho hoL _ (by assumption)) rfl rfl
  · vrunRSJ FatSvj_subst
    exact jR (y15R R d s Ls hs hLs _ _ _ _ _ h1 h2 _ (by assumption)) rfl rfl

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- The copy loop's LAST trip (nleft = 1): blocks 2 → 6 → 7, the count's end, to block 8. Its own declaration (one trip per
  declaration: the heartbeat budget is per declaration; bf-262/263/264). -/
theorem s2R0 (ds : BitVec 64) (hdsB : ds.toNat ≤ 2 ^ 60) :
    ∀ (nl : BitVec 64) (o : Int), 0 + 1 = nl.toNat → o + nl.toNat = ds.toNat → 0 ≤ o → o ≤ Ls →
      SRSvj R d s 2 ds ds nl 0 o o := by
    intro nl o hk hinv ho hoL σ hσ
    refine goR 2 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    refine goR 6 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    refine goR 7 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    refine jR (y8R R d s Ls hs hLs ds hdsB _ _ ?_ _ (by assumption)) rfl rfl
    unfold AtR8
    refine Or.inl ⟨?_, ho, hoL, Or.inl ?_⟩
    · show (nl + 18446744073709551615#64).toNat = 0
      rw [toNat_dec64 nl (by omega)]; omega
    · omega

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- Block 5, the copy loop's back edge, to block 2, given the loop's hypothesis. Its own declaration: bf-262/263/264/266/267 show
  the budget is spent CUMULATIVELY over one trip's blocks (the failing site moved to the trip's end once block 3 was fixed). Block
  3 hands block 5 `(5, ds, ds, nl', 0, o+1, o+1)` (read from T's term). -/
theorem s5R (ds : BitVec 64) (k : Nat)
    (ih : ∀ (nl : BitVec 64) (o : Int), k + 1 = nl.toNat → o + nl.toNat = ds.toNat → 0 ≤ o → o ≤ Ls →
      SRSvj R d s 2 ds ds nl 0 o o)
    (nl : BitVec 64) (o : Int) (hk : k + 1 = nl.toNat) (hinv : o + nl.toNat = ds.toNat) (ho : 0 ≤ o) (hoL : o ≤ Ls) :
    SRSvj R d s 5 ds ds nl 0 o o := by
  intro σ hσ
  refine goR 5 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
  exact jR (ih _ _ hk hinv ho hoL _ (by assumption)) rfl rfl

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- Block 3 (the src load, the movechk guard, the dst store, the zero test), entered with nleft already decremented (block 2 hands
  `(3, ds, ds, nl', 0, o, o)`): the copied zero goes 4 → 7 → 8; otherwise block 5. Its own declaration. -/
theorem s3R (ds : BitVec 64) (hdsB : ds.toNat ≤ 2 ^ 60) (k : Nat)
    (ih : ∀ (nl : BitVec 64) (o : Int), k + 1 = nl.toNat → o + nl.toNat = ds.toNat → 0 ≤ o → o ≤ Ls →
      SRSvj R d s 2 ds ds nl 0 o o)
    (nl : BitVec 64) (o : Int) (hk : k + 1 = nl.toNat) (hinv : o + 1 + nl.toNat = ds.toNat) (ho : 0 ≤ o) (hoL : o ≤ Ls) :
    SRSvj R d s 3 ds ds nl 0 o o := by
  intro σ hσ
  refine goR 3 rfl rfl rfl ?_; vrunRSBJ FatSvj_subst
  · refine goR 4 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    refine goR 7 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    refine jR (y8R R d s Ls hs hLs ds hdsB _ _ ?_ _ (by assumption)) rfl rfl
    unfold AtR8
    exact Or.inr ⟨by omega, by omega, by omega⟩
  · exact jR (s5R R d s Ls hs hLs ds k ih _ _ hk (by omega) (by omega) (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- The copy loop at while.cond (block 2), by induction on nleft: o + nleft = dsize, nleft ≥ 1, 0 ≤ o ≤ Ls. One trip (blocks 2,
  3, 5) per step, each block group its own declaration (s3R, s5R); block 3's src load succeeds only below Ls; the break
  (3 → 4 → 7) reaches 8, and the last trip is s2R0. -/
theorem s2R (ds : BitVec 64) (hdsB : ds.toNat ≤ 2 ^ 60) :
    ∀ (k : Nat) (nl : BitVec 64) (o : Int), k + 1 = nl.toNat → o + nl.toNat = ds.toNat → 0 ≤ o → o ≤ Ls →
      SRSvj R d s 2 ds ds nl 0 o o := by
  intro k
  induction k with
  | zero => exact s2R0 R d s Ls hs hLs ds hdsB
  | succ k ih =>
    intro nl o hk hinv ho hoL σ hσ
    refine goR 2 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    refine jR (s3R R d s Ls hs hLs ds hdsB k ih _ o ?_ ?_ ho hoL _ (by assumption)) rfl rfl
    · show k + 1 = (nl + 18446744073709551615#64).toNat
      rw [toNat_dec64 nl (by omega)]; omega
    · show o + 1 + ((nl + 18446744073709551615#64).toNat : Int) = ds.toNat
      rw [toNat_dec64 nl (by omega)]; omega

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- Block 0: dsize = 0 goes to block 8; otherwise blocks 1 and 2, with nleft = dsize and every offset 0. -/
theorem s0R (ds : BitVec 64) (hdsB : ds.toNat ≤ 2 ^ 60) (da nl : BitVec 64) : SRSvj R d s 0 ds da nl 0 0 0 := by
  intro σ hσ
  refine goR 0 rfl rfl rfl ?_
  by_cases h0 : ds.toNat = 0
  · vrunRSJ FatSvj_subst
    refine jR (y8R R d s Ls hs hLs ds hdsB _ _ ?_ _ (by assumption)) rfl rfl
    exact Or.inl ⟨h0, Int.le_refl 0, by omega, Or.inr ⟨rfl, h0⟩⟩
  · vrunRSJ FatSvj_subst
    refine goR 1 rfl rfl rfl ?_; vrunRSJ FatSvj_subst
    exact jR (s2R R d s Ls hs hLs ds hdsB (ds.toNat - 1) ds 0 (by omega) (by omega) (Int.le_refl 0) (by omega) _
      (by assumption)) rfl rfl

end

#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- **strlcpy_cvj_srcInRange.** The closed cap-var instance evaluates in-range atoms at every configuration of its ⟶₂ run, on
    every store in which src's region has length Ls ≤ 2⁶⁰, when dsize as size_t is ≤ 2⁶⁰. No fact about dst's region and no
    cell value is assumed. -/
theorem strlcpy_cvj_srcInRange (d s dsize : Int) (Ls : Nat) (σ : Store) (hs : σ.R.lookup s = some Ls) (hLs : Ls ≤ 2 ^ 60)
    (hds : (BitVec.ofInt 64 dsize).toNat ≤ 2 ^ 60) : SrcInRange (eSvj' d s dsize, σ) := by
  rw [eSvj'_eq]
  vrunRSJ FatSvj_subst
  exact jR (s0R σ.R d s Ls hs hLs _ hds _ _ σ rfl) rfl rfl

end Brownfield.SRCSJ

#print axioms Brownfield.SRCSJ.y15R
#print axioms Brownfield.SRCSJ.y12R
#print axioms Brownfield.SRCSJ.y8R
#print axioms Brownfield.SRCSJ.s2R0
#print axioms Brownfield.SRCSJ.s5R
#print axioms Brownfield.SRCSJ.s3R
#print axioms Brownfield.SRCSJ.s2R
#print axioms Brownfield.SRCSJ.s0R
#print axioms Brownfield.SRCSJ.strlcpy_cvj_srcInRange
