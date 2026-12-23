/-
  STATUS-vir row 722 cares_encode_fixed stage 3, a PROBE before the pin (no prediction rides on it): eight of the writer's 33
  blocks, chosen because each carries a shape no earlier S2B stage 3 stepped: block 9's jump state holds `not[cmp]` (land.rhs),
  block 10 branches on a state bool, block 14 is an unchecked `bin add 64` on a symbolic word, block 16 a `cmp ult 64` on one,
  block 18 a trunc, a toIntU and a STORE into q0 with no q0 region hypothesis (`srcR_stR` takes none), block 25 a load, q0's
  movechk probe and a store, block 31 an `ofInt 64` of `(t + 1) − 0` then a `trunc 32`, block 32 the default `ret`. Each block
  lemma takes its successors as hypotheses (SrcKv's form). What fails, and where, decides the pin's design.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenCaresFixedCv

namespace Brownfield.SRCFP
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.FV
open Brownfield.CS (sC dRetC bv32)

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRF (R : Finmap (fun _ : Int => Nat)) (q0 name : Int) (k : Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int)
    (b15 b31 : Bool) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatFv (sC k rv ln t m p q0 name b15 b31), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatFv)) = some (.const (.int k)))
    (hb : (splitN 64 tl_cares_encode_fixed_mcv_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatFv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatFv) := by hinr [Brownfield.CS.sC, Brownfield.CS.bv32, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CS.sC, Brownfield.CS.bv32, Brownfield.SU.bv]) : SrcInRange (.app FatFv a, σ) :=
  enterR k fv_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatFv)) = some (.const (.int 32)))
    (h : SrcInRange (((raiseT dRetC).subst 0 v).subst 0 FatFv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatFv) := by hinr [Brownfield.CS.sC, Brownfield.CS.bv32, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CS.sC, Brownfield.CS.bv32, Brownfield.SU.bv]) : SrcInRange (.app FatFv a, σ) := by
  rw [← fv_default] at h
  exact enter_defaultR 32 fv_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatFv a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.CS.sC, Brownfield.CS.bv32, Brownfield.SU.bv]) :
    SrcInRange (.app FatFv a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (q0 name : Int) (Ln : Nat) (hf : R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)
include hf hLn

/-- Block 32 (the default): `ret retval`. -/
theorem f32R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) : SRF R q0 name 32 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold dRetC
  vrunRSN FatFv_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatFv_subst])

/-- Block 31 (while.end): the guard on t + 1 decided from 0 ≤ t, q0's probe at t, `*q++ = 0` (a store into q0, no q0
  region), `ofInt 64` of (t + 1) − 0, `trunc 32`, then block 32. -/
theorem f31R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60) :
    SRF R q0 name 31 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : t ≤ 1152921504606846976 := htL
  refine goR 31 rfl rfl rfl ?_; vrunRSN FatFv_subst
  all_goals exact jR (f32R R q0 name Ln hf hLn _ ln (t + 1) m p b15 b31 _ (by assumption)) rfl rfl

/-- Block 25 (if.end52): name[p] loaded, the guard on t + 1 decided, q0's probe, `*q++ = c` (a store into q0), then 26. -/
theorem f25R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)
    (H26 : SRF R q0 name 26 rv ln (t + 1) m p b15 b31) : SRF R q0 name 25 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : t ≤ 1152921504606846976 := htL
  refine goR 25 rfl rfl rfl ?_; vrunRSN FatFv_subst
  all_goals exact jR (H26 _ (by assumption)) rfl rfl

/-- Block 18 (if.end30): `trunc 8` of len, the guard on t + 1 decided, q0's probe, `*q++ = len` (a store into q0), then 19
  with p := name.addr. -/
theorem f18R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)
    (H19 : SRF R q0 name 19 rv ln (t + 1) m m b15 b31) : SRF R q0 name 18 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : t ≤ 1152921504606846976 := htL
  refine goR 18 rfl rfl rfl ?_; vrunRSN FatFv_subst
  all_goals exact jR (H19 _ (by assumption)) rfl rfl

/-- Block 16 (for.end): `cmp ult 64` of 63 and len, a data test: block 17 or block 18. -/
theorem f16R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool)
    (H17 : SRF R q0 name 17 rv ln t m p b15 b31) (H18 : SRF R q0 name 18 rv ln t m p b15 b31) :
    SRF R q0 name 16 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 16 rfl rfl rfl ?_; vrunRSN FatFv_subst
  all_goals first
    | exact jR (H17 _ (by assumption)) rfl rfl
    | exact jR (H18 _ (by assumption)) rfl rfl

/-- Block 14 (if.end25): `len++` (an unchecked `bin add 64` on a symbolic word), then block 15. -/
theorem f14R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool)
    (H15 : ∀ ln' : BitVec 64, SRF R q0 name 15 rv ln' t m p b15 b31) : SRF R q0 name 14 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 14 rfl rfl rfl ?_; vrunRSN FatFv_subst
  all_goals exact jR (H15 _ _ (by assumption)) rfl rfl

/-- Block 10 (land.end): a branch on the state bool b15: block 11 or block 16. -/
theorem f10R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool)
    (H11 : SRF R q0 name 11 rv ln t m p b15 b31) (H16 : SRF R q0 name 16 rv ln t m p b15 b31) :
    SRF R q0 name 10 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 10 rfl rfl rfl ?_; vrunRSN FatFv_subst
  all_goals first
    | exact jR (H11 _ (by assumption)) rfl rfl
    | exact jR (H16 _ (by assumption)) rfl rfl

/-- Block 9 (land.rhs): name[p] loaded, `cmp eq` with '.', then block 10 with b15 := `not[cmp]` IN THE JUMP STATE. -/
theorem f9R (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ p) (hpL : p ≤ (Ln : Int))
    (H10 : ∀ b : Bool, SRF R q0 name 10 rv ln t m p b b31) : SRF R q0 name 9 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 9 rfl rfl rfl ?_; vrunRSN FatFv_subst
  all_goals exact jR (H10 _ _ (by assumption)) rfl rfl

end

end Brownfield.SRCFP

#print axioms Brownfield.SRCFP.f32R
#print axioms Brownfield.SRCFP.f31R
#print axioms Brownfield.SRCFP.f25R
#print axioms Brownfield.SRCFP.f18R
#print axioms Brownfield.SRCFP.f16R
#print axioms Brownfield.SRCFP.f14R
#print axioms Brownfield.SRCFP.f10R
#print axioms Brownfield.SRCFP.f9R
