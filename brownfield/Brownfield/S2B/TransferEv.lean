/-
  STATUS-vir row 722 cares_encode stage 2 (PREDICTIONS-CARES-ENCODE-STATICS WS3): the 1.11.0 writer's two L2 values (stage 0b,
  `EV.cares_p1_cv_value` and `EV.cares_p1_cv_value_tight` over `eEv'`) carried onto the TYPED instance that S2B's chain compiles,
  through S1, as this row's TransferFv (tools/mk_cares_encode_s2.py): a ⟶₂ `ret` of the typed instance is an IR `done` of its
  `lowerT` (`s1_refines`), which is `eEv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eEv'` (`s1_converse`). No ⟶₂ lemma is
  new. Partial correctness only.
-/
import Brownfield.S2B.StaticsEv
import Brownfield.GreenCaresEncCvVT
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR put)
open Brownfield.CS (bv32 enc retC)
open Brownfield.CP (labsLt)

set_option maxRecDepth 200000 in
/-- WS3: the typed instance and `eEv'` have one IR program. -/
theorem wv_lowerT_link (name q0 : Int) :
    lowerT (instL 0 [.const (.cap name), .const (.cap q0)] eTyW) = lowerT (EV.eEv' q0 name) := rfl

set_option maxRecDepth 200000 in
theorem wv_frag_typed (name q0 : Int) :
    Fragment.ok (instL 0 [.const (.cap name), .const (.cap q0)] eTyW) = true := rfl

set_option maxRecDepth 200000 in
theorem wv_frag_eEv' (name q0 : Int) : Fragment.ok (EV.eEv' q0 name) = true := rfl

/-- WS3: every ⟶₂ run of S2B's typed instance that returns, returns retC (enc s) as `bits 32` (s: name's bytes before its
  FIRST zero at z), with name unchanged and q0 holding (enc s).1 (fq beyond it). cares_p1_cv_value's hypotheses: the zero at
  z inside name's region, no zero before it (NoZ), every label shorter than 2^31 (labsLt), and a room of z + 2. -/
theorem wv_value_typed (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hroom : z + 2 ≤ (Lq : Int))
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (bv32 (retC (enc (bsR name fn z 0)))) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt name Ln fn ∗ RegionAt q0 Lq (put q0 (enc (bsR name fn z 0)).1 fq)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (wv_frag_typed name q0) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [wv_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (wv_frag_eEv' name q0) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := EV.cares_p1_cv_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hroom σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

/-- WS3 (tight): the same value and post from cares_p1_cv_value_tight's TIGHT room, |(enc s).1| ≤ Lq, in place of
  z + 2 (the room row 709's `cares_versions` gives this writer: cntK, the VULNERABLE count, is NOT always z + 2). -/
theorem wv_value_typed_tight (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (bv32 (retC (enc (bsR name fn z 0)))) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt name Ln fn ∗ RegionAt q0 Lq (put q0 (enc (bsR name fn z 0)).1 fq)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (wv_frag_typed name q0) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [wv_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (wv_frag_eEv' name q0) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := EV.cares_p1_cv_value_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.wv_lowerT_link
#print axioms Brownfield.S2BS.wv_frag_typed
#print axioms Brownfield.S2BS.wv_frag_eEv'
#print axioms Brownfield.S2BS.wv_value_typed
#print axioms Brownfield.S2BS.wv_value_typed_tight
