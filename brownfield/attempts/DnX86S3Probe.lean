/-
  STATUS-vir row 850 PROBE (PREDICTIONS-DN-X86-S3P; hand-written; NOT a result): musl v1.1.2 __dn_expand's hardened term at
  STAGE 3 (SrcInRange over GreenDnJ's `FatDn`), before any frame is written. Each example enters one block with the stage-3
  steppers, prints its goals and ends in `sorry` at the jump leaves. It reads:
  (1) b3, the phi slot (B3: `cond`, then `sext`, `toIntS`) and B4's re-read of dest.addr: where the stepper stops, and whether
      a split of its undecidable guard closes with `cond`'s i32 bounds in context;
  (2) b7, the outer loop's test, decided BY CASES at a ghost `iv` (L2's d7 form: srcR_ite_true/false with L2's `sx_slt`), the
      fact the outer loop's measure needs (stage 3's own steppers only SPLIT a constant test);
  (3) b29, the checked `i + 2` by srcR_mop with L2's `addNsw2`; (4) b17, the checked `b + 1` by srcR_mopW (every word);
  (5) b9's and b15's guards, split; (6) the heartbeats of the three FLAGGED blocks b11, b22, b23 (elaboration and kernel).
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnJ3
import Brownfield.S2B.SrcSel
import Brownfield.S2B.SrcRW
import Mathlib.Util.CountHeartbeats

set_option Elab.async false

namespace Brownfield.SRCDNP
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

theorem goRD {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 DNV.FatDn)) = some (.const (.int k)))
    (hb : (splitN 62 dn_expand_fixed_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 DNV.FatDn, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 DNV.FatDn) := by hinr [DNV.sDn])
    (hA : Atom.InR₂ a := by hinr [DNV.sDn]) : SrcInRange (.app DNV.FatDn a, σ) :=
  enterR k DNV.dn_chain ha hv hb hI hA h

/-- An i32 slot widened by `sext` to 64 bits keeps its i32 bounds (the phi slot's and j's). -/
theorem sxB (x : BitVec 32) : -2147483648 ≤ (x.signExtend 64).toInt ∧ (x.signExtend 64).toInt < 2147483648 := by
  rw [DNV.sxI]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  omega

/-- sxB at the stepped width's spelling (card width-show-before-tonat). -/
theorem sxBW (x : BitVec 32) : -2147483648 ≤ (BitVec.signExtend Width.w64.n x).toInt ∧
    (BitVec.signExtend Width.w64.n x).toInt < 2147483648 := sxB x

section
variable (s_space s_retval s_space_addr s_len s_i s_j s_cond : BitVec 32) (en src p dend da base dest s_end s_src : Int)

/-- E3a (b3, cond.end): the stepper from the entry, no help: where it stops, and the phi slot's form there. -/
example (σ : Store) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 3 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  refine goRD 3 rfl rfl rfl ?_; vrunRSNJ DNV.FatDn_subst
  trace_state
  all_goals sorry

/-- E3b (b3): cond's i32 bounds in context, 0 ≤ da ≤ Ld; the undecidable guard `da + ix = 0` split, then `p = en`. -/
example (σ : Store) (R : Finmap (fun _ : Int => Nat)) (Lb Ld : Nat) (hσ : σ.R = R) (hB : R.lookup base = some Lb)
    (hD : R.lookup dest = some Ld) (hLd : Ld ≤ 2 ^ 60) (hda0 : 0 ≤ da) (hdaL : da ≤ (Ld : Int)) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 3 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  obtain ⟨hc1, hc2⟩ := sxB s_cond
  obtain ⟨hc3, hc4⟩ := sxBW s_cond
  have h60 : Ld ≤ 1152921504606846976 := hLd
  refine goRD 3 rfl rfl rfl ?_; vrunRSNJ DNV.FatDn_subst
  all_goals (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_)
  all_goals vrunRSNJ DNV.FatDn_subst
  all_goals (try (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_))
  trace_state
  all_goals sorry

/-- E7 (b7, for.cond): `sext i < end − 0` decided by cases at i = ofInt 32 iv, 0 ≤ iv ≤ en + 1, 0 ≤ en ≤ 65,535. -/
example (σ : Store) (iv : Int) (hi0 : 0 ≤ iv) (hie : iv ≤ en + 1) (he0 : 0 ≤ en) (he1 : en ≤ 65535) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 7 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j en src p dend da base
      dest s_cond s_end s_src), σ) := by
  refine goRD 7 rfl rfl rfl ?_; vnorm DNV.FatDn_subst
  iterate 3 (vstepRSNJ; try vnorm DNV.FatDn_subst)
  by_cases hlt : iv < en
  · refine srcR_ite_true rfl (congrArg some ((DNV.sx_slt (by omega) (by omega) (by omega) (by omega)).trans
      (decide_eq_true (by omega)))) (inR_of_noPrim rfl) ?_
    trace_state
    sorry
  · refine srcR_ite_false rfl (congrArg some ((DNV.sx_slt (by omega) (by omega) (by omega) (by omega)).trans
      (decide_eq_false (by omega)))) (inR_of_noPrim rfl) ?_
    trace_state
    sorry

/-- E29 (b29, for.inc): `i := chk addNsw i 2` at i = ofInt 32 iv by srcR_mop and L2's addNsw2. -/
example (σ : Store) (iv : Int) (hi0 : 0 ≤ iv) (hi1 : iv + 2 < 2147483648) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 29 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j en src p dend da base
      dest s_cond s_end s_src), σ) := by
  refine goRD 29 rfl rfl rfl ?_; vnorm DNV.FatDn_subst
  refine srcR_mop (vs := [.const (.bits .w32 (BitVec.ofInt 32 iv)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 2))])
    (c := .bits .w32 (BitVec.ofInt 32 (iv + 2))) rfl
    (by rw [constsOf_two, Option.bind_some]; exact DNV.addNsw2 hi0 hi1) (inRL_of_noPrim rfl) ?_
  vrunRSNJ DNV.FatDn_subst
  trace_state
  all_goals sorry

/-- E17 (b17, if.then36): base's cell p re-read (B4), its poison join, then `chk addNsw (zext b) 1` by srcR_mopW. -/
example (σ : Store) (R : Finmap (fun _ : Int => Nat)) (Lb : Nat) (hσ : σ.R = R) (hB : R.lookup base = some Lb)
    (hLb : Lb ≤ 2 ^ 60) (hp0 : 0 ≤ p) (hpL : p ≤ 1152921504606846976) (he0 : 0 ≤ en) (he1 : en ≤ 65535) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 17 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  refine goRD 17 rfl rfl rfl ?_; vrunRSNJ DNV.FatDn_subst
  all_goals (refine Brownfield.SRW.srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_))
  all_goals vrunRSNJ DNV.FatDn_subst
  trace_state
  all_goals sorry

/-- E9 (b9, if.then6): the guard `p + 1 = end`, split. -/
example (σ : Store) (hp0 : -1152921504606846976 ≤ p) (hpL : p ≤ 1152921504606846976) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 9 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  refine goRD 9 rfl rfl rfl ?_; vrunRSNJ DNV.FatDn_subst
  all_goals (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_)
  all_goals vrunRSNJ DNV.FatDn_subst
  trace_state
  all_goals sorry

/-- E15 (b15, if.end32): p := `0 + toIntS (sext j)`; the guard `0 + ix = 0` split; base's probe at ix − 1. -/
example (σ : Store) (R : Finmap (fun _ : Int => Nat)) (Lb : Nat) (hσ : σ.R = R) (hB : R.lookup base = some Lb) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 15 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  obtain ⟨hc1, hc2⟩ := sxB s_j
  obtain ⟨hc3, hc4⟩ := sxBW s_j
  refine goRD 15 rfl rfl rfl ?_; vrunRSNJ DNV.FatDn_subst
  all_goals (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_)
  all_goals vrunRSNJ DNV.FatDn_subst
  trace_state
  all_goals sorry

/-- E11 (b11, if.end11, FLAGGED, WALKED 216,284): cells p and p + 1, two poison joins, `chk shl 32 … 8`. -/
#count_heartbeats in
example (σ : Store) (R : Finmap (fun _ : Int => Nat)) (Lb : Nat) (hσ : σ.R = R) (hB : R.lookup base = some Lb)
    (hLb : Lb ≤ 2 ^ 60) (hp0 : 0 ≤ p) (hpL : p ≤ 1152921504606846976) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 11 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  refine goRD 11 rfl rfl rfl ?_; vrunRSNJ DNV.FatDn_subst
  trace_state
  all_goals sorry

/-- E22 (b22, while.body, FLAGGED, WALKED 233,503): `*dest++ = *++p` with both movechk guards decided. -/
#count_heartbeats in
example (σ : Store) (R : Finmap (fun _ : Int => Nat)) (Lb Ld : Nat) (hσ : σ.R = R) (hB : R.lookup base = some Lb)
    (hD : R.lookup dest = some Ld) (hp0 : 0 ≤ p) (hpL : p ≤ 1152921504606846976) (hda0 : 0 ≤ da)
    (hdaL : da ≤ 1152921504606846976) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 22 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  refine goRD 22 rfl rfl rfl ?_; vrunRSNJ DNV.FatDn_subst
  trace_state
  all_goals sorry

/-- E23 (b23, while.end, FLAGGED, WALKED 240,132): b22's shape with two selects (`vrunRSNJS`). -/
#count_heartbeats in
example (σ : Store) (R : Finmap (fun _ : Int => Nat)) (Lb Ld : Nat) (hσ : σ.R = R) (hB : R.lookup base = some Lb)
    (hD : R.lookup dest = some Ld) (hp0 : 0 ≤ p) (hpL : p ≤ 1152921504606846976) (hda0 : 0 ≤ da)
    (hdaL : da ≤ 1152921504606846976) :
    SrcInRange (.app DNV.FatDn (DNV.sDn 23 s_space s_retval s_space_addr s_len s_i s_j en src p dend da base dest s_cond s_end
      s_src), σ) := by
  refine goRD 23 rfl rfl rfl ?_; vrunRSNJS DNV.FatDn_subst
  trace_state
  all_goals sorry

end

end Brownfield.SRCDNP

#print axioms Brownfield.SRCDNP.sxB
#print axioms Brownfield.SRCDNP.goRD
