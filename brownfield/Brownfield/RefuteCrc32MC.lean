/-
  STATUS-vir row 561 CM2's red (attempts/CRC32V-REDS.md CM2-R): WITHOUT hinit, CM2's value claim over T's PROBED term is FALSE, by
  RefuteCrc32V's route. The witness store `wst [0] 256` (buf one cell 0 at cap 0; the table, 256 cells of 0, at cap 1) meets the
  claim's precondition. A triple would give, through `s1_value`, that T's own S1 run of `tl_crc32_mcj 0 0 1 1` finishes with the
  spec's 0xd202ef8d. `zrunM`, by evaluation, shows that it finishes with 0xff000000. The run passes the tail's one probe (a load of
  cell 0). The fuel, 300, was stated before the run: T's interpreter finishes this input in 91 steps. The control: under hinit
  (the probed term's own initializer at cap 1), CM2's instance returns the spec's value.
-/
import Brownfield.RefuteCrc32V
import Brownfield.GreenCrc32MCV

namespace Brownfield.CMR
open VIRC VIRL1 VIRL2
open Brownfield.SR (pre_of wst byteF)
open Brownfield.CR (bv)
open Brownfield.CM (eCrcM)
open Brownfield.CRV (PostCV)
open Brownfield.CRS (crc32Val)
open Brownfield.CRR (preZ doneB64 doneB64_spec spec0)
open Brownfield.CMV (crc32_mcj_value)

theorem frag_mcj (a b c d : Int) : Fragment.ok (eCrcM a b c d) = true := rfl
set_option maxRecDepth 200000 in
theorem lift_mcj (a b c d : Int) : lowerT (eCrcM a b c d) = tl_crc32_mcj a b c d := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- T's own S1 run of the probed term on the witness (the zero table) finishes with 0xff000000. -/
theorem zrunM : doneB64 (runIR 300 (.run (tl_crc32_mcj 0 0 1 1) [] [], wst [0] 256)) (BitVec.ofNat 64 0xff000000) = true := by
  decide

/-- CM2-R: at the zero table, no triple over the probed term gives the spec's value. -/
theorem crc32_mcj_value_refuted_zero_table :
    ¬ Triple (RegionAt 0 1 (byteF [0]) ∗ RegionAt 1 256 (fun _ => 0)) (eCrcM 0 0 1 1)
      (PostCV 0 1 1 (byteF [0]) (fun _ => 0) (crc32Val 0 (byteF [0]) 0 1)) := by
  rw [spec0]
  intro htr
  obtain ⟨hpre, hwf⟩ := preZ
  obtain ⟨hsafe, hpost⟩ := htr (wst [0] 256) Store.empty hpre (disj_symm (disj_empty_left _))
    (by rwa [store_empty_union_right])
  have hval := s1_value (eCrcM 0 0 1 1) (frag_mcj 0 0 1 1) (wst [0] 256 ⊎ Store.empty)
    (fun w => w = bv (BitVec.ofNat 64 0xd202ef8d)) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _, _, _, hQ⟩ := hpost a σ' hs; ⟨w, hw, hQ.1⟩)
  rw [lift_mcj, store_empty_union_right] at hval
  obtain ⟨m, hm⟩ := runIR_irn 300 (.run (tl_crc32_mcj 0 0 1 1) [] [], wst [0] 256)
  have hrun := zrunM
  generalize runIR 300 (.run (tl_crc32_mcj 0 0 1 1) [] [], wst [0] 256) = T at hrun hm
  obtain ⟨s, σT⟩ := T
  have hs := doneB64_spec hrun
  subst hs
  obtain ⟨w, σ', heq, hw⟩ := hval m _ hm (by simp [stepIR])
  subst hw
  have hx := congrArg (fun t : St × Store => match t.1 with | .done (.const (.bits _ y)) => y.toNat | _ => 0) heq
  simp [valOf, bv, Width.n] at hx

/-- CM2's statement with hinit DROPPED. -/
def ValueNoInit : Prop :=
  ∀ (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int), (BitVec.ofInt 64 len).toNat ≤ Lb →
    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCrcM crc b len g)
      (PostCV b g Lb fb fg (crc32Val crc fb b (BitVec.ofInt 64 len).toNat))

/-- CM2-R: the probed claim without hinit is false (its instance at the witness is refuted). -/
theorem mcj_value_noinit_false : ¬ ValueNoInit := fun h =>
  crc32_mcj_value_refuted_zero_table (h 0 1 0 1 1 (byteF [0]) (fun _ => 0) (by decide))

/-- The control: under hinit (the probed term's initializer at cap 1), CM2's instance returns the spec's 0xd202ef8d. -/
example : Triple (RegionAt 0 1 (byteF [0]) ∗ RegionAt 1 256 (fun a => tl_crc32_mcj_crc_table_init.getD (a - 1).toNat 0))
    (eCrcM 0 0 1 1)
    (PostCV 0 1 1 (byteF [0]) (fun a => tl_crc32_mcj_crc_table_init.getD (a - 1).toNat 0) (BitVec.ofNat 64 0xd202ef8d)) := by
  rw [← spec0]
  exact crc32_mcj_value 0 1 0 1 1 _ _ (by decide) (fun j _ => by simp)

end Brownfield.CMR

#print axioms Brownfield.CMR.zrunM
#print axioms Brownfield.CMR.crc32_mcj_value_refuted_zero_table
#print axioms Brownfield.CMR.mcj_value_noinit_false
