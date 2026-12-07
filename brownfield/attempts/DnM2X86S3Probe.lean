/-
  STATUS-vir row 874 PROBE (PREDICTIONS-DN-M2-X86-S3P; hand-written; NOT a result): the agent-written musl fix M2's hardened term
  at STAGE 3 (SrcInRange over GreenDnM2H's `FatDnM2`), before any frame is written. Each example enters one block with the
  stage-3 steppers, prints its goals and ends in `sorry` at the jump leaves. It reads what PRICE-MUSL-M2-X86-S3 left open:
  (1) E11, b11: M2's changed compare `sle (ofInt 64 (p − 0)) (sext 32 64 j)` DECIDED by cases at a FREE word j, through `sleY`
      (stated here), the fact the outer loop's measure needs on the pointer path;
  (2) E13, b13: the pointer write p := 0 + toIntS (sext j), with the sext bound at the stepper's spelling (`sxBP`) in context,
      its guard split; the jump's p value is READ (trace_state), for the loop's measure;
  (3) E18, b18 `chk subNsw space j` and E19, b19 `chk addNsw j (−1)`, by srcR_mopW (every word);
  (4) E0, b0: the clamp's test `256 < space`.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnM2H
import Brownfield.S2B.SrcSel
import Brownfield.S2B.SrcRW

namespace Brownfield.SRCDNM2P
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

theorem goRD {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 DNV.M2.FatDnM2)) = some (.const (.int k)))
    (hb : (splitN 54 dn_expand_m2_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 DNV.M2.FatDnM2, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 DNV.M2.FatDnM2) := by hinr [DNV.One.sDn1])
    (hA : Atom.InR₂ a := by hinr [DNV.One.sDn1]) : SrcInRange (.app DNV.M2.FatDnM2 a, σ) :=
  enterR k DNV.M2.dnM2_chain ha hv hb hI hA h

/-- An i32 slot widened by `sext` to 64 bits keeps its i32 bounds (v1.1.2's probe `sxB`). -/
theorem sxB (x : BitVec 32) : -2147483648 ≤ (x.signExtend 64).toInt ∧ (x.signExtend 64).toInt < 2147483648 := by
  rw [DNV.sxI]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  omega

/-- sxB at the stage-3 stepper's spelling, implicits included (S2B/SrcDn.lean's `sxBP`, RESULTS-DN-X86-S3B ADDENDUM 2). -/
theorem sxBP (x : BitVec 32) :
    -2147483648 ≤ @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x) ∧
    @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x) < 2147483648 := sxB x

/-- b11's compare at a FREE word j (GreenDnJ3's `sle_sx` takes j as `ofInt 32 a`; stage 3's slot is any word). -/
theorem sleY (y : BitVec 32) {e : Int} (he1 : -9223372036854775808 ≤ e) (he2 : e < 9223372036854775808) :
    (BitVec.ofInt 64 e).sle (y.signExtend 64) = decide (e ≤ y.toInt) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.sle_iff_toInt_le, DNV.sxI, toInt64 he1 he2]

section
variable (s_space s_retval s_space_addr s_len s_j : BitVec 32) (ea sa p da base dest s_end s_src : Int)

/-- E0 (b0, entry): the clamp's test `256 < space`, no help. -/
example (σ : Store) :
    SrcInRange (.app DNV.M2.FatDnM2 (DNV.One.sDn1 0 s_space s_retval s_space_addr s_len s_j ea sa p da base dest s_end s_src),
      σ) := by
  refine goRD 0 rfl rfl rfl ?_; vrunRSNJ DNV.M2.FatDnM2_subst
  trace_state
  all_goals sorry

/-- E11 (b11, if.end19): `ofInt 64 (p − 0) ≤ sext j` (signed) DECIDED by cases through sleY, p in the frame's region. -/
example (σ : Store) (hp0 : -1152921504606846976 ≤ p) (hpL : p ≤ 1152921504606846976) :
    SrcInRange (.app DNV.M2.FatDnM2 (DNV.One.sDn1 11 s_space s_retval s_space_addr s_len s_j ea sa p da base dest s_end s_src),
      σ) := by
  refine goRD 11 rfl rfl rfl ?_; vnorm DNV.M2.FatDnM2_subst
  iterate 3 (vstepRSNJ; try vnorm DNV.M2.FatDnM2_subst)
  by_cases hle : p ≤ s_j.toInt
  · refine srcR_ite_true rfl (congrArg some ((sleY s_j (by omega) (by omega)).trans (decide_eq_true (by omega))))
      (inR_of_noPrim rfl) ?_
    trace_state
    sorry
  · refine srcR_ite_false rfl (congrArg some ((sleY s_j (by omega) (by omega)).trans (decide_eq_false (by omega))))
      (inR_of_noPrim rfl) ?_
    trace_state
    sorry

/-- E13 (b13, if.end27): p := `0 + toIntS (sext j)`; the guard `0 + ix = 0` split; base's probe at ix − 1. -/
example (σ : Store) (R : Finmap (fun _ : Int => Nat)) (Lb : Nat) (hσ : σ.R = R) (hB : R.lookup base = some Lb) :
    SrcInRange (.app DNV.M2.FatDnM2 (DNV.One.sDn1 13 s_space s_retval s_space_addr s_len s_j ea sa p da base dest s_end s_src),
      σ) := by
  obtain ⟨hc1, hc2⟩ := sxBP s_j
  refine goRD 13 rfl rfl rfl ?_; vrunRSNJ DNV.M2.FatDnM2_subst
  all_goals (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_)
  all_goals vrunRSNJ DNV.M2.FatDnM2_subst
  trace_state
  all_goals sorry

/-- E18 (b18, if.end42): `space := chk subNsw space j` by srcR_mopW. -/
example (σ : Store) :
    SrcInRange (.app DNV.M2.FatDnM2 (DNV.One.sDn1 18 s_space s_retval s_space_addr s_len s_j ea sa p da base dest s_end s_src),
      σ) := by
  refine goRD 18 rfl rfl rfl ?_; vrunRSNJ DNV.M2.FatDnM2_subst
  all_goals (refine Brownfield.SRW.srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_))
  all_goals vrunRSNJ DNV.M2.FatDnM2_subst
  trace_state
  all_goals sorry

/-- E19 (b19, while.cond): `dec := chk addNsw j (−1)` by srcR_mopW, then the test `dec ≠ 0`. -/
example (σ : Store) :
    SrcInRange (.app DNV.M2.FatDnM2 (DNV.One.sDn1 19 s_space s_retval s_space_addr s_len s_j ea sa p da base dest s_end s_src),
      σ) := by
  refine goRD 19 rfl rfl rfl ?_; vrunRSNJ DNV.M2.FatDnM2_subst
  all_goals (refine Brownfield.SRW.srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_))
  all_goals vrunRSNJ DNV.M2.FatDnM2_subst
  trace_state
  all_goals sorry

end

end Brownfield.SRCDNM2P

#print axioms Brownfield.SRCDNM2P.sxBP
#print axioms Brownfield.SRCDNM2P.sleY
