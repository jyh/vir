/-
  [row 738 1.11.0-writer stage 3, PREDICTIONS-HARDENED-EJ-4: DERIVED from SrcEv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 14 poison statements are stepped with no hand step]
  STATUS-vir row 722 cares_encode stage 3 (PREDICTIONS-CARES-ENCODE-SRC WR1, WR2, WR3): c-ares 1.11.0's VULNERABLE writer's
  cap-var closed instance `eEj'` evaluates in-range atoms at EVERY configuration of its ⟶₂ run (`SrcInRange`), on every store in
  which name's region has length Ln ≤ 2⁶⁰; q0 has NO region hypothesis, and no cell value, NoZ, zero byte, room or label bound is
  assumed. The 1.12.0 writer's SrcFv, re-aimed by tools/mk_cares_encode_src.py: the same 33 blocks, three loops and invariants
  (outer 0 ≤ t ≤ m ≤ Ln by (Ln − m); count 0 ≤ p ≤ Ln by (Ln − p); copy m ≤ p ≤ Ln, 0 ≤ t ≤ p + 1 by (Ln − p)); len is a `bits 32`
  word here, and block 14's CHECKED `len++` is stepped by SrcRW's `srcR_mopW` at every word (cares_count's k5R shape), so an
  overflowing label is a stuck run and the claim needs no label bound.
-/
import Brownfield.S2B.SrcRN
import Brownfield.S2B.SrcRW
import Brownfield.GreenCaresEncCvJ
import Brownfield.S2B.StepJ

namespace Brownfield.SRCWJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRW Brownfield.EJ
open Brownfield.CP (sC dRetC)
open Brownfield.CS (bv32)

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRF (R : Finmap (fun _ : Int => Nat)) (q0 name : Int) (k : Nat) (rv : BitVec 32) (ln : BitVec 32) (t m p : Int)
    (b15 b31 : Bool) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatEj (sC k rv ln t m p q0 name b15 b31), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatEj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_cares_encode_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatEj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatEj) := by hinr [Brownfield.CP.sC, Brownfield.CS.bv32])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CP.sC, Brownfield.CS.bv32]) : SrcInRange (.app FatEj a, σ) :=
  enterR k ej_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatEj)) = some (.const (.int 32)))
    (h : SrcInRange (((raiseT dRetC).subst 0 v).subst 0 FatEj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatEj) := by hinr [Brownfield.CP.sC, Brownfield.CS.bv32])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CP.sC, Brownfield.CS.bv32]) : SrcInRange (.app FatEj a, σ) := by
  rw [← ej_default] at h
  exact enter_defaultR 32 ej_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatEj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.CP.sC, Brownfield.CS.bv32]) :
    SrcInRange (.app FatEj a, σ) :=
  jumpR h ha ha' hA

/-- The probe's blocks state t's bound as `t ≤ 2 ^ 60`; omega reads the numeral. -/
theorem le60 {x : Int} (h : x ≤ 1152921504606846976) : x ≤ 2 ^ 60 := h

section
variable (R : Finmap (fun _ : Int => Nat)) (q0 name : Int) (Ln : Nat) (hf : R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)
include hf hLn

/-- Block 32 (the default): `ret retval`. -/
theorem f32R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) : SRF R q0 name 32 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold dRetC
  vrunRSNJ FatEj_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatEj_subst])

/-- Block 31 (while.end): the guard on t + 1 decided from 0 ≤ t, q0's probe at t, `*q++ = 0` (a store into q0, no q0
  region), `ofInt 64` of (t + 1) − 0, `trunc 32`, then block 32. -/
theorem f31R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) :
    SRF R q0 name 31 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : t ≤ 1152921504606846976 := htL
  refine goR 31 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals exact jR (f32R R q0 name Ln hf hLn _ ln (t + 1) m p b15 b31 _ (by assumption)) rfl rfl

/-- Block 30 (while.end.loopexit): block 31. -/
theorem f30R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) :
    SRF R q0 name 30 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 30 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (f31R R q0 name Ln hf hLn rv ln t m p b15 b31 h0 htL _ (by assumption)) rfl rfl

/-- Block 28 (if.then58): block 31. -/
theorem f28R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) :
    SRF R q0 name 28 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 28 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (f31R R q0 name Ln hf hLn rv ln t m p b15 b31 h0 htL _ (by assumption)) rfl rfl

/-- Block 29 (if.end59): `name = p + 1` past the dot (the guard on p + 1 decided from 0 ≤ p; its probe reads name[p]), back to
  block 4 with m := p + 1. -/
theorem f29R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H4 : SRF R q0 name 4 rv ln t (p + 1) p b15 b31) : SRF R q0 name 29 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 29 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H4 _ (by assumption)) rfl rfl

/-- Block 27 (for.end56): name[p] loaded (so p < Ln), a NEGATED test (`*p != 0`), split: block 29 or block 28. -/
theorem f27R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H29 : p < (Ln : Int) → SRF R q0 name 29 rv ln t m p b15 b31) (H28 : p < (Ln : Int) → SRF R q0 name 28 rv ln t m p b15 b31) :
    SRF R q0 name 27 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 27 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H29 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H28 (by omega) _ (by assumption)) rfl rfl

/-- Block 26 (for.inc54): `p++` (the guard decided from 0 ≤ p; its probe reads name[p]), back to block 19 at p + 1. -/
theorem f26R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H19 : SRF R q0 name 19 rv ln t m (p + 1) b15 b31) : SRF R q0 name 26 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 26 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H19 _ (by assumption)) rfl rfl

/-- Block 25 (if.end52): name[p] loaded, the guard on t + 1 decided, q0's probe, `*q++ = c` (a store into q0), then 26. -/
theorem f25R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)
    (H26 : SRF R q0 name 26 rv ln (t + 1) m p b15 b31) : SRF R q0 name 25 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : t ≤ 1152921504606846976 := htL
  refine goR 25 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals exact jR (H26 _ (by assumption)) rfl rfl

/-- Block 24 (if.then50): `p++` past the backslash (the guard decided; its probe reads name[p]), then block 25 at p + 1. -/
theorem f24R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H25 : SRF R q0 name 25 rv ln t m (p + 1) b15 b31) : SRF R q0 name 24 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 24 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H25 _ (by assumption)) rfl rfl

/-- Block 23 (land.lhs.true45): name[p + 1] loaded (so p + 1 < Ln), a NEGATED test, split: block 24 or block 25. -/
theorem f23R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H24 : p + 1 < (Ln : Int) → SRF R q0 name 24 rv ln t m p b15 b31) (H25 : SRF R q0 name 25 rv ln t m p b15 b31) :
    SRF R q0 name 23 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 23 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H24 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H25 _ (by assumption)) rfl rfl

/-- Block 22 (for.body41): name[p] loaded, a data test (`== '\\'`, a constant), split: block 23 or block 25. -/
theorem f22R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H23 : SRF R q0 name 23 rv ln t m p b15 b31) (H25 : SRF R q0 name 25 rv ln t m p b15 b31) :
    SRF R q0 name 22 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 22 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H23 _ (by assumption)) rfl rfl
    | exact jR (H25 _ (by assumption)) rfl rfl

/-- Block 21 (land.end40): a branch on the state bool b31: block 22 or block 27. -/
theorem f21R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H22 : SRF R q0 name 22 rv ln t m p b15 b31) (H27 : SRF R q0 name 27 rv ln t m p b15 b31) :
    SRF R q0 name 21 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 21 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H22 _ (by assumption)) rfl rfl
    | exact jR (H27 _ (by assumption)) rfl rfl

/-- Block 20 (land.rhs36): name[p] loaded, `cmp eq` with '.', then block 21 with b31 := `not[cmp]` IN THE JUMP STATE (f9R's
  shape). -/
theorem f20R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p ≤ (Ln : Int))
    (H21 : ∀ b : Bool, SRF R q0 name 21 rv ln t m p b15 b) : SRF R q0 name 20 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 20 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals exact jR (H21 _ _ (by assumption)) rfl rfl

/-- Block 19 (for.cond33): name[p] loaded (so p < Ln), a NEGATED test (`*p != 0`), split: block 20, or block 21 with
  b31 := false. -/
theorem f19B (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H20 : p < (Ln : Int) → SRF R q0 name 20 rv ln t m p b15 b31)
    (H21 : p < (Ln : Int) → SRF R q0 name 21 rv ln t m p b15 false) : SRF R q0 name 19 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 19 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H20 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H21 (by omega) _ (by assumption)) rfl rfl

/-- The COPY loop at block 19, by strong induction on (Ln − p).toNat: m ≤ p ≤ Ln, 0 ≤ t ≤ p + 1. A pass loads name[p] (p < Ln),
  stores at t (block 25; t ≤ p + 1 ≤ Ln) and returns through block 26 at t + 1 and p' + 1, p' = p or p + 1 < Ln after block 24.
  Its exit (block 21 false) is H27, at the same bounds. -/
theorem f19R (rv : BitVec 32) (ln : BitVec 32) (m : Int) (b15 : Bool)
    (H27 : ∀ (t p : Int) (b31 : Bool), 0 ≤ t → t ≤ p + 1 → m ≤ p → p ≤ (Ln : Int) →
      SRF R q0 name 27 rv ln t m p b15 b31) :
    ∀ (k : Nat) (t p : Int) (b31 : Bool), k = ((Ln : Int) - p).toNat → 0 ≤ m → m ≤ p → p ≤ (Ln : Int) → 0 ≤ t →
      t ≤ p + 1 → SRF R q0 name 19 rv ln t m p b15 b31 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t p b31 hk hm hmp hpL ht0 htp
    have h60 : Ln ≤ 1152921504606846976 := hLn
    have H25 : ∀ (p' : Int) (b31' : Bool), p ≤ p' → p' < (Ln : Int) → t ≤ p' + 1 →
        SRF R q0 name 25 rv ln t m p' b15 b31' := fun p' b31' h1 h2 h3 =>
      f25R R q0 name Ln hf hLn rv ln t m p' b15 b31' ht0 (le60 (by omega))
        (f26R R q0 name Ln hf hLn rv ln (t + 1) m p' b15 b31' (by omega) h2
          (ih _ (by omega) (t + 1) (p' + 1) b31' rfl hm (by omega) (by omega) (by omega) (by omega)))
    have H21 : ∀ b : Bool, p < (Ln : Int) → SRF R q0 name 21 rv ln t m p b15 b := fun b hlt =>
      f21R R q0 name Ln hf hLn rv ln t m p b15 b
        (f22R R q0 name Ln hf hLn rv ln t m p b15 b
          (f23R R q0 name Ln hf hLn rv ln t m p b15 b (by omega) hlt
            (fun h1 => f24R R q0 name Ln hf hLn rv ln t m p b15 b (by omega) hlt
              (H25 (p + 1) b (by omega) h1 (by omega)))
            (H25 p b (Int.le_refl p) hlt htp))
          (H25 p b (Int.le_refl p) hlt htp))
        (H27 t p b ht0 htp hmp hpL)
    exact f19B R q0 name Ln hf hLn rv ln t m p b15 b31
      (fun hlt => f20R R q0 name Ln hf hLn rv ln t m p b15 b31 (by omega) hpL (fun b => H21 b hlt))
      (fun hlt => H21 false hlt)

/-- Block 18 (if.end30): `trunc 8` of len, the guard on t + 1 decided, q0's probe, `*q++ = len` (a store into q0), then 19
  with p := name.addr. -/
theorem f18R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)
    (H19 : SRF R q0 name 19 rv ln (t + 1) m m b15 b31) : SRF R q0 name 18 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : t ≤ 1152921504606846976 := htL
  refine goR 18 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals exact jR (H19 _ (by assumption)) rfl rfl

/-- Block 17 (if.then29): a label over 63 bytes, `ret -1` (block 32). -/
theorem f17R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) : SRF R q0 name 17 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 17 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (f32R R q0 name Ln hf hLn _ ln t m p b15 b31 _ (by assumption)) rfl rfl

/-- Block 16 (for.end): `cmp slt 32` of 63 and len, a data test: block 17 or block 18. -/
theorem f16R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H17 : SRF R q0 name 17 rv ln t m p b15 b31) (H18 : SRF R q0 name 18 rv ln t m p b15 b31) :
    SRF R q0 name 16 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 16 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H17 _ (by assumption)) rfl rfl
    | exact jR (H18 _ (by assumption)) rfl rfl

/-- Block 15 (for.inc): `p++` (the guard decided from 0 ≤ p; its probe reads name[p]), back to block 8 at p + 1. -/
theorem f15R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H8 : SRF R q0 name 8 rv ln t m (p + 1) b15 b31) : SRF R q0 name 15 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 15 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H8 _ (by assumption)) rfl rfl

/-- Block 14 (if.end25): `len++`, a CHECKED `chk addNsw .w32` (an overflow is a stuck run), by SrcRW's `srcR_mopW` at every
  word, then block 15 (cares_count's k5R shape). -/
theorem f14R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H15 : ∀ ln' : BitVec 32, SRF R q0 name 15 rv ln' t m p b15 b31) : SRF R q0 name 14 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 14 rfl rfl rfl ?_; vnorm FatEj_subst
  refine srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_)
  vrunRSNJ FatEj_subst
  exact jR (H15 y _ (by assumption)) rfl rfl

/-- Block 13 (if.then23): `p++` past the backslash (the guard decided; its probe reads name[p]), then block 14 at p + 1. -/
theorem f13R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H14 : SRF R q0 name 14 rv ln t m (p + 1) b15 b31) : SRF R q0 name 13 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 13 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H14 _ (by assumption)) rfl rfl

/-- Block 12 (land.lhs.true19): name[p + 1] loaded (so p + 1 < Ln), a NEGATED test, split: block 13 or block 14. -/
theorem f12R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p < (Ln : Int))
    (H13 : p + 1 < (Ln : Int) → SRF R q0 name 13 rv ln t m p b15 b31) (H14 : SRF R q0 name 14 rv ln t m p b15 b31) :
    SRF R q0 name 12 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 12 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H13 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H14 _ (by assumption)) rfl rfl

/-- Block 11 (for.body): name[p] loaded, a data test (`== '\\'`, a constant), split: block 12 or block 14. -/
theorem f11R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H12 : SRF R q0 name 12 rv ln t m p b15 b31) (H14 : SRF R q0 name 14 rv ln t m p b15 b31) :
    SRF R q0 name 11 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 11 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H12 _ (by assumption)) rfl rfl
    | exact jR (H14 _ (by assumption)) rfl rfl

/-- Block 10 (land.end): a branch on the state bool b15: block 11 or block 16. -/
theorem f10R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H11 : SRF R q0 name 11 rv ln t m p b15 b31) (H16 : SRF R q0 name 16 rv ln t m p b15 b31) :
    SRF R q0 name 10 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 10 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H11 _ (by assumption)) rfl rfl
    | exact jR (H16 _ (by assumption)) rfl rfl

/-- Block 9 (land.rhs): name[p] loaded, `cmp eq` with '.', then block 10 with b15 := `not[cmp]` IN THE JUMP STATE. -/
theorem f9R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p ≤ (Ln : Int))
    (H10 : ∀ b : Bool, SRF R q0 name 10 rv ln t m p b b31) : SRF R q0 name 9 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 9 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals exact jR (H10 _ _ (by assumption)) rfl rfl

/-- Block 8 (for.cond): name[p] loaded (so p < Ln), a NEGATED test (`*p != 0`), split: block 9, or block 10 with b15 := false. -/
theorem f8B (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H9 : p < (Ln : Int) → SRF R q0 name 9 rv ln t m p b15 b31)
    (H10 : p < (Ln : Int) → SRF R q0 name 10 rv ln t m p false b31) : SRF R q0 name 8 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 8 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H9 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H10 (by omega) _ (by assumption)) rfl rfl

/-- The COUNT loop at block 8, by strong induction on (Ln − p).toNat: 0 ≤ p ≤ Ln (t and m are not touched). A pass loads
  name[p] (p < Ln) and returns through blocks 14 (len++) and 15 at p' + 1, p' = p or p + 1 < Ln after block 13. Its exit (block 10
  false) is H16, at every len, p and b15. -/
theorem f8R (rv : BitVec 32) (t m : Int) (b31 : Bool)
    (H16 : ∀ (ln : BitVec 32) (p : Int) (b15 : Bool), SRF R q0 name 16 rv ln t m p b15 b31) :
    ∀ (k : Nat) (ln : BitVec 32) (p : Int) (b15 : Bool), k = ((Ln : Int) - p).toNat → 0 ≤ p → p ≤ (Ln : Int) →
      SRF R q0 name 8 rv ln t m p b15 b31 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ln p b15 hk h0 hpL
    have h60 : Ln ≤ 1152921504606846976 := hLn
    have H14 : ∀ (ln' : BitVec 32) (p' : Int) (b15' : Bool), p ≤ p' → p' < (Ln : Int) →
        SRF R q0 name 14 rv ln' t m p' b15' b31 := fun ln' p' b15' h1 h2 =>
      f14R R q0 name Ln hf hLn rv ln' t m p' b15' b31 (fun ln'' =>
        f15R R q0 name Ln hf hLn rv ln'' t m p' b15' b31 (by omega) h2
          (ih _ (by omega) ln'' (p' + 1) b15' rfl (by omega) (by omega)))
    have H10 : ∀ b : Bool, p < (Ln : Int) → SRF R q0 name 10 rv ln t m p b b31 := fun b hlt =>
      f10R R q0 name Ln hf hLn rv ln t m p b b31
        (f11R R q0 name Ln hf hLn rv ln t m p b b31
          (f12R R q0 name Ln hf hLn rv ln t m p b b31 h0 hlt
            (fun h1 => f13R R q0 name Ln hf hLn rv ln t m p b b31 h0 hlt (H14 ln (p + 1) b (by omega) h1))
            (H14 ln p b (Int.le_refl p) hlt))
          (H14 ln p b (Int.le_refl p) hlt))
        (H16 ln p b)
    exact f8B R q0 name Ln hf hLn rv ln t m p b15 b31
      (fun hlt => f9R R q0 name Ln hf hLn rv ln t m p b15 b31 h0 hpL (fun b => H10 b hlt))
      (fun hlt => H10 false hlt)

/-- Block 7 (if.end10): len := 0, p := name, then the count loop (block 8). -/
theorem f7R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H8 : ∀ ln' : BitVec 32, SRF R q0 name 8 rv ln' t m m b15 b31) : SRF R q0 name 7 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 7 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H8 _ _ (by assumption)) rfl rfl

/-- Block 6 (if.then9): an empty label, `ret -1` (block 32). -/
theorem f6R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) : SRF R q0 name 6 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 6 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (f32R R q0 name Ln hf hLn _ ln t m p b15 b31 _ (by assumption)) rfl rfl

/-- Block 5 (while.body): name[m] loaded, a data test (`== '.'`, a constant), split: block 6 or block 7. -/
theorem f5R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H7 : SRF R q0 name 7 rv ln t m p b15 b31) : SRF R q0 name 5 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 5 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (f6R R q0 name Ln hf hLn rv ln t m p b15 b31 _ (by assumption)) rfl rfl
    | exact jR (H7 _ (by assumption)) rfl rfl

/-- Block 4 (while.cond): name[m] loaded (so m < Ln), a NEGATED test (`*name != 0`), split: block 5 or block 30. -/
theorem f4B (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H5 : m < (Ln : Int) → SRF R q0 name 5 rv ln t m p b15 b31)
    (H30 : m < (Ln : Int) → SRF R q0 name 30 rv ln t m p b15 b31) : SRF R q0 name 4 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 4 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H5 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H30 (by omega) _ (by assumption)) rfl rfl

/-- The OUTER loop at block 4, by strong induction on (Ln − m).toNat: 0 ≤ t ≤ m ≤ Ln. A pass loads name[m] (m < Ln), counts the
  label (block 8's loop from p = m), stores its length byte at t (block 18; t ≤ m < Ln), copies it (block 19's loop from t + 1
  and p = m), and returns through blocks 27 and 29 at m' = p + 1 > m with t' ≤ p + 1 = m'. No walking here: the block lemmas
  are assembled in term mode, as d4 assembles the safety triple's. -/
theorem f4R (rv : BitVec 32) :
    ∀ (k : Nat) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool), k = ((Ln : Int) - m).toNat → 0 ≤ t → t ≤ m →
      m ≤ (Ln : Int) → SRF R q0 name 4 rv ln t m p b15 b31 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ln t m p b15 b31 hk ht0 htm hmL
    have h60 : Ln ≤ 1152921504606846976 := hLn
    have hm : 0 ≤ m := by omega
    exact f4B R q0 name Ln hf hLn rv ln t m p b15 b31
      (fun hlt => f5R R q0 name Ln hf hLn rv ln t m p b15 b31
        (f7R R q0 name Ln hf hLn rv ln t m p b15 b31 (fun ln0 =>
          f8R R q0 name Ln hf hLn rv t m b31
            (fun ln' p' b15' => f16R R q0 name Ln hf hLn rv ln' t m p' b15' b31
              (f17R R q0 name Ln hf hLn rv ln' t m p' b15' b31)
              (f18R R q0 name Ln hf hLn rv ln' t m p' b15' b31 ht0 (le60 (by omega))
                (f19R R q0 name Ln hf hLn rv ln' m b15'
                  (fun t'' p'' b31'' h0'' htp'' hmp'' hpL'' =>
                    f27R R q0 name Ln hf hLn rv ln' t'' m p'' b15' b31''
                      (fun hlt'' => f29R R q0 name Ln hf hLn rv ln' t'' m p'' b15' b31'' (by omega) hlt''
                        (ih _ (by omega) ln' t'' (p'' + 1) p'' b15' b31'' rfl h0'' htp'' (by omega)))
                      (fun hlt'' => f28R R q0 name Ln hf hLn rv ln' t'' m p'' b15' b31'' h0'' (le60 (by omega))))
                  _ (t + 1) m b31 rfl hm (Int.le_refl m) hmL (by omega) (by omega))))
            _ ln0 m b15 rfl hm hmL)))
      (fun hlt => f30R R q0 name Ln hf hLn rv ln t m p b15 b31 ht0 (le60 (by omega)))

/-- Block 3 (if.end): block 4. -/
theorem f3R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H4 : SRF R q0 name 4 rv ln t m p b15 b31) : SRF R q0 name 3 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 3 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H4 _ (by assumption)) rfl rfl

/-- Block 2 (if.then, `strcmp(name, ".") == 0`): `name++` (the guard on m + 1 decided from 0 ≤ m; its probe reads name[m]),
  then block 3 at m + 1. -/
theorem f2R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ m) (hmL : m < (Ln : Int))
    (H3 : SRF R q0 name 3 rv ln t (m + 1) p b15 b31) : SRF R q0 name 2 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 2 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  exact jR (H3 _ (by assumption)) rfl rfl

/-- Block 1 (land.lhs.true): name[m + 1] loaded (so m + 1 < Ln), a data test (`== 0`, a constant), split: block 2 or block 3. -/
theorem f1R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ m) (hmL : m ≤ (Ln : Int))
    (H2 : m + 1 < (Ln : Int) → SRF R q0 name 2 rv ln t m p b15 b31) (H3 : SRF R q0 name 3 rv ln t m p b15 b31) :
    SRF R q0 name 1 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 1 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H2 (by omega) _ (by assumption)) rfl rfl
    | exact jR (H3 _ (by assumption)) rfl rfl

/-- Block 0 (entry): name[0] loaded, a data test (`== '.'`, a constant), split: block 1 or block 3, each at retval = 0,
  len = 0, t = m = p = 0. Then the outer loop at t = 0, m ∈ {0, 1}. -/
theorem f0R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool) : SRF R q0 name 0 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  have H3 : ∀ (rv' : BitVec 32) (ln' : BitVec 32) (m' : Int), 0 ≤ m' → m' ≤ (Ln : Int) →
      SRF R q0 name 3 rv' ln' 0 m' 0 b15 b31 := fun rv' ln' m' h1 h2 =>
    f3R R q0 name Ln hf hLn rv' ln' 0 m' 0 b15 b31
      (f4R R q0 name Ln hf hLn rv' _ ln' 0 m' 0 b15 b31 rfl (Int.le_refl 0) h1 h2)
  have H1 : ∀ (rv' : BitVec 32) (ln' : BitVec 32), SRF R q0 name 1 rv' ln' 0 0 0 b15 b31 := fun rv' ln' =>
    f1R R q0 name Ln hf hLn rv' ln' 0 0 0 b15 b31 (Int.le_refl 0) (by omega)
      (fun h1 => f2R R q0 name Ln hf hLn rv' ln' 0 0 0 b15 b31 (Int.le_refl 0) (by omega)
        (H3 rv' ln' 1 (by omega) (by omega)))
      (H3 rv' ln' 0 (Int.le_refl 0) (by omega))
  refine goR 0 rfl rfl rfl ?_; vrunRSNJ FatEj_subst
  all_goals first
    | exact jR (H1 _ _ _ (by assumption)) rfl rfl
    | exact jR (H3 _ _ 0 (Int.le_refl 0) (by omega) _ (by assumption)) rfl rfl

end

/-- **cares_p1_cvj_srcInRange.** c-ares 1.11.0's VULNERABLE writer's closed cap-var instance evaluates in-range atoms at every
    configuration of its ⟶₂ run, on every store in which name's region has length Ln ≤ 2⁶⁰. q0 is free: no region, no length,
    no room is assumed (a store past q0's region is a stuck run), and no cell value, NoZ or zero byte of name. -/
theorem cares_p1_cvj_srcInRange (q0 name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln)
    (hLn : Ln ≤ 2 ^ 63) : SrcInRange (eEj' q0 name, σ) := by
  rw [eEj'_eq]
  exact jR (f0R σ.R q0 name Ln hf hLn _ _ 0 0 0 false false σ rfl) rfl rfl

end Brownfield.SRCWJ

#print axioms Brownfield.SRCWJ.f32R
#print axioms Brownfield.SRCWJ.f31R
#print axioms Brownfield.SRCWJ.f25R
#print axioms Brownfield.SRCWJ.f19R
#print axioms Brownfield.SRCWJ.f18R
#print axioms Brownfield.SRCWJ.f14R
#print axioms Brownfield.SRCWJ.f9R
#print axioms Brownfield.SRCWJ.f8R
#print axioms Brownfield.SRCWJ.f4R
#print axioms Brownfield.SRCWJ.f0R
#print axioms Brownfield.SRCWJ.cares_p1_cvj_srcInRange
