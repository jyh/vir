/-
  [row 738 fixed-writer stages 1+2, PREDICTIONS-HARDENED-FJ-4: DERIVED from TransferFv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer; then by hand: `hbyte` in fj_value_typed and fj_value_typed_tight]
  STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS FS3): the writer's two L2 values (stage
  0b, `FJ.cares_fixed_cvj_value` and `FJ.cares_fixed_cvj_value_tight` over `eFj'`) carried onto the TYPED instance that S2B's chain
  compiles, through S1, as this row's TransferKv (tools/mk_cares_encode_fixed_s2.py): a ⟶₂ `ret` of the typed instance is an IR
  `done` of its `lowerT` (`s1_refines`), which is `eFj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eFj'` (`s1_converse`).
  No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsFj
import Brownfield.GreenCaresFixedCvJVT
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR put)
open Brownfield.CS (bv32 enc retC)

set_option maxRecDepth 200000 in
/-- FS3: the typed instance and `eFj'` have one IR program. -/
theorem fj_lowerT_link (name q0 : Int) :
    lowerT (instL 0 [.const (.cap name), .const (.cap q0)] eTyFj) = lowerT (FJ.eFj' q0 name) := rfl

set_option maxRecDepth 200000 in
theorem fj_frag_typed (name q0 : Int) :
    Fragment.ok (instL 0 [.const (.cap name), .const (.cap q0)] eTyFj) = true := rfl

set_option maxRecDepth 200000 in
theorem fj_frag_eFj' (name q0 : Int) : Fragment.ok (FJ.eFj' q0 name) = true := rfl

/-- FS3: every ⟶₂ run of S2B's typed instance that returns, returns retC (enc s) as `bits 32` (s: name's bytes before its
  FIRST zero at z), with name unchanged and q0 holding (enc s).1 (fq beyond it). cares_fixed_cvj_value's hypotheses: the zero
  at z inside name's region, no zero before it (NoZ), z < 2^64, and a room of z + 2 (the size function's return; the room
  row 709's `cares_versions` and item 5 compose). -/
theorem fj_value_typed (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int)) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyFj, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (bv32 (retC (enc (bsR name fn z 0)))) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt name Ln fn ∗ RegionAt q0 Lq (put q0 (enc (bsR name fn z 0)).1 fq)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (fj_frag_typed name q0) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [fj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (fj_frag_eFj' name q0) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := FJ.cares_fixed_cvj_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom hbyte σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

/-- FS3 (tight): the same value and post from cares_fixed_cvj_value_tight's TIGHT room, |(enc s).1| ≤ Lq, in place of
  z + 2. -/
theorem fj_value_typed_tight (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz64 : z < 2 ^ 64) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyFj, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (bv32 (retC (enc (bsR name fn z 0)))) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt name Ln fn ∗ RegionAt q0 Lq (put q0 (enc (bsR name fn z 0)).1 fq)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (fj_frag_typed name q0) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [fj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (fj_frag_eFj' name q0) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := FJ.cares_fixed_cvj_value_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hOutL hbyte σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.fj_lowerT_link
#print axioms Brownfield.S2BS.fj_frag_typed
#print axioms Brownfield.S2BS.fj_frag_eFj'
#print axioms Brownfield.S2BS.fj_value_typed
#print axioms Brownfield.S2BS.fj_value_typed_tight
