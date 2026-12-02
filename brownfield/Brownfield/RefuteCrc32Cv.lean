/-
  STATUS-vir row 567 CW4–CW5 (PREDICTIONS-CRC32-CV-VALUE): WITHOUT hinit, CW2's value claim over T's `--cap-var` term, closed, is
  FALSE, by RefuteCrc32MC's route. The witness store `wst [0] 256` (buf one cell 0 at cap 0; the table, 256 cells of 0, at cap 1)
  meets the claim's precondition. A triple would give, through `s1_value`, that T's own S1 run of the closed term's lowering
  finishes with the spec's 0xd202ef8d. `zrunCv`, by evaluation, shows that it finishes with 0xff000000. The run is of
  `lowerT (eCv' 0 0 1 1)` itself (the cap-var term has no closed Code of T's to lift to), at fuel 300. The control: under hinit
  (the cap-var term's own initializer at cap 1), CW2's instance returns the spec's value.
-/
import Brownfield.RefuteCrc32V
import Brownfield.GreenCrc32CvV

namespace Brownfield.CVR
open VIRC VIRL1 VIRL2
open Brownfield.SR (pre_of wst byteF)
open Brownfield.CR (bv)
open Brownfield.CVS (eCv')
open Brownfield.CRV (PostCV)
open Brownfield.CRS (crc32Val)
open Brownfield.CRR (preZ doneB64 doneB64_spec spec0)
open Brownfield.CVV (crc32_cv_value)

set_option maxRecDepth 200000 in
theorem frag_cv (a b c d : Int) : Fragment.ok (eCv' a b c d) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- T's own S1 run of the closed cap-var term's lowering on the witness (the zero table) finishes with 0xff000000. -/
theorem zrunCv : doneB64 (runIR 300 (.run (lowerT (eCv' 0 0 1 1)) [] [], wst [0] 256)) (BitVec.ofNat 64 0xff000000) = true := by
  decide

/-- CW4: at the zero table, no triple over the closed cap-var term gives the spec's value. -/
theorem crc32_cv_value_refuted_zero_table :
    ¬ Triple (RegionAt 0 1 (byteF [0]) ∗ RegionAt 1 256 (fun _ => 0)) (eCv' 0 0 1 1)
      (PostCV 0 1 1 (byteF [0]) (fun _ => 0) (crc32Val 0 (byteF [0]) 0 1)) := by
  rw [spec0]
  intro htr
  obtain ⟨hpre, hwf⟩ := preZ
  obtain ⟨hsafe, hpost⟩ := htr (wst [0] 256) Store.empty hpre (disj_symm (disj_empty_left _))
    (by rwa [store_empty_union_right])
  have hval := s1_value (eCv' 0 0 1 1) (frag_cv 0 0 1 1) (wst [0] 256 ⊎ Store.empty)
    (fun w => w = bv (BitVec.ofNat 64 0xd202ef8d)) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _, _, _, hQ⟩ := hpost a σ' hs; ⟨w, hw, hQ.1⟩)
  rw [store_empty_union_right] at hval
  obtain ⟨m, hm⟩ := runIR_irn 300 (.run (lowerT (eCv' 0 0 1 1)) [] [], wst [0] 256)
  have hrun := zrunCv
  generalize runIR 300 (.run (lowerT (eCv' 0 0 1 1)) [] [], wst [0] 256) = T at hrun hm
  obtain ⟨s, σT⟩ := T
  have hs := doneB64_spec hrun
  subst hs
  obtain ⟨w, σ', heq, hw⟩ := hval m _ hm (by simp [stepIR])
  subst hw
  have hx := congrArg (fun t : St × Store => match t.1 with | .done (.const (.bits _ y)) => y.toNat | _ => 0) heq
  simp [valOf, bv, Width.n] at hx

/-- CW2's statement with hinit DROPPED. -/
def ValueNoInitCv : Prop :=
  ∀ (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int), (BitVec.ofInt 64 len).toNat ≤ Lb →
    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCv' crc b len g)
      (PostCV b g Lb fb fg (crc32Val crc fb b (BitVec.ofInt 64 len).toNat))

/-- CW4: the cap-var claim without hinit is false (its instance at the witness is refuted). -/
theorem cv_value_noinit_false : ¬ ValueNoInitCv := fun h =>
  crc32_cv_value_refuted_zero_table (h 0 1 0 1 1 (byteF [0]) (fun _ => 0) (by decide))

/-- CW5, the control: under hinit (the cap-var term's initializer at cap 1), CW2's instance returns the spec's 0xd202ef8d. -/
example : Triple (RegionAt 0 1 (byteF [0]) ∗ RegionAt 1 256 (fun a => tl_crc32_cv_crc_table_init.getD (a - 1).toNat 0))
    (eCv' 0 0 1 1)
    (PostCV 0 1 1 (byteF [0]) (fun a => tl_crc32_cv_crc_table_init.getD (a - 1).toNat 0) (BitVec.ofNat 64 0xd202ef8d)) := by
  rw [← spec0]
  exact crc32_cv_value 0 1 0 1 1 _ _ (by decide) (fun j _ => by simp)

end Brownfield.CVR

#print axioms Brownfield.CVR.zrunCv
#print axioms Brownfield.CVR.crc32_cv_value_refuted_zero_table
#print axioms Brownfield.CVR.cv_value_noinit_false
