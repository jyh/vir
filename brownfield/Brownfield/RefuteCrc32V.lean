/-
  STATUS-vir row 556 (PREDICTIONS-CRC32-VALUE CV8 (b)): WITHOUT htab the value claim is FALSE, by TLRefute's route as RefuteUnesc
  and RefuteAdlerV run it. RefuteUnesc's two-region store `wst [0] 256` (buf one cell 0 at cap 0; the table, 256 cells of 0, at cap
  1) meets the claim's precondition. A triple would give, through `s1_value`, that T's own S1 run of `tl_crc32_v1 0 0 1 1` finishes
  with the spec's 0xd202ef8d. `zrun`, by kernel evaluation, shows that it finishes with 0xff000000 (a zero table makes each round a
  plain shift). The fuel, 300, was stated before the run: T's interpreter finishes this input in 87 steps (a scratch run: 0xff000000
  here, 0xd202ef8d with zlib's table, 87 steps each). The controls: the spec's value at this input is 0xd202ef8d (`spec0`), and the
  green claim's instance under htab (zlib's table at cap 1) returns it.
-/
import Brownfield.RefuteUnesc
import Brownfield.NoStickV
import Brownfield.GreenCrc32V

namespace Brownfield.CRR
open VIRC VIRL1 VIRL2
open Brownfield.SR (pre_of wst byteF)
open Brownfield.CR (eCrcV1 bv)
open Brownfield.CRV (PostCV crc32_v1_value)
open Brownfield.CRS (crc32Val)

theorem frag_crc (a b c d : Int) : Fragment.ok (eCrcV1 a b c d) = true := rfl
theorem lift_crc (a b c d : Int) : lowerT (eCrcV1 a b c d) = tl_crc32_v1 a b c d := rfl

/-- The witness store meets the precondition (RefuteUnesc's pre_of). -/
theorem preZ : (RegionAt 0 [0].length (byteF [0]) ∗ RegionAt [0].length 256 (fun _ => 0)) (wst [0] 256) ∧
    Store.WF (wst [0] 256) := pre_of [0] 256 (by decide) (by decide) rfl rfl (by decide) (by decide)

/-- A finished run whose value is `bits 64 x` (RefuteAdlerV's). -/
def doneB64 (s : St × Store) (x : BitVec 64) : Bool :=
  match s.1 with
  | .done (.const (.bits .w64 y)) => decide (y = x)
  | _ => false

theorem doneB64_spec {s : St} {σ : Store} {x : BitVec 64} (h : doneB64 (s, σ) x = true) :
    s = .done (.const (.bits .w64 x)) := by
  unfold doneB64 at h
  split at h
  · rename_i y heq
    simp only [decide_eq_true_eq] at h
    subst h
    exact heq
  · simp at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- T's own S1 run on the witness (the zero table) finishes with 0xff000000. -/
theorem zrun : doneB64 (runIR 300 (.run (tl_crc32_v1 0 0 1 1) [] [], wst [0] 256)) (BitVec.ofNat 64 0xff000000) = true := by
  decide

/-- The control (i): the spec's value at this input. -/
theorem spec0 : crc32Val 0 (byteF [0]) 0 1 = BitVec.ofNat 64 0xd202ef8d := by decide +kernel

/-- CV8 (b): at the zero table, no triple gives the spec's value. -/
theorem crc32_value_refuted_zero_table :
    ¬ Triple (RegionAt 0 1 (byteF [0]) ∗ RegionAt 1 256 (fun _ => 0)) (eCrcV1 0 0 1 1)
      (PostCV 0 1 1 (byteF [0]) (fun _ => 0) (crc32Val 0 (byteF [0]) 0 1)) := by
  rw [spec0]
  intro htr
  obtain ⟨hpre, hwf⟩ := preZ
  obtain ⟨hsafe, hpost⟩ := htr (wst [0] 256) Store.empty hpre (disj_symm (disj_empty_left _))
    (by rwa [store_empty_union_right])
  have hval := s1_value (eCrcV1 0 0 1 1) (frag_crc 0 0 1 1) (wst [0] 256 ⊎ Store.empty)
    (fun w => w = bv (BitVec.ofNat 64 0xd202ef8d)) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _, _, _, hQ⟩ := hpost a σ' hs; ⟨w, hw, hQ.1⟩)
  rw [lift_crc, store_empty_union_right] at hval
  obtain ⟨m, hm⟩ := runIR_irn 300 (.run (tl_crc32_v1 0 0 1 1) [] [], wst [0] 256)
  have hrun := zrun
  generalize runIR 300 (.run (tl_crc32_v1 0 0 1 1) [] [], wst [0] 256) = T at hrun hm
  obtain ⟨s, σT⟩ := T
  have hs := doneB64_spec hrun
  subst hs
  obtain ⟨w, σ', heq, hw⟩ := hval m _ hm (by simp [stepIR])
  subst hw
  have hx := congrArg (fun t : St × Store => match t.1 with | .done (.const (.bits _ y)) => y.toNat | _ => 0) heq
  simp [valOf, bv, Width.n] at hx

/-- CV1's statement with htab DROPPED. -/
def ValueNoTab : Prop :=
  ∀ (crc len b t : Int) (Lb : Nat) (fb ft : Int → Int), (BitVec.ofInt 64 len).toNat ≤ Lb →
    Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (eCrcV1 crc b len t)
      (PostCV b t Lb fb ft (crc32Val crc fb b (BitVec.ofInt 64 len).toNat))

/-- CV8 (b): the claim without htab is false (its instance at the witness is refuted). -/
theorem value_notab_false : ¬ ValueNoTab := fun h =>
  crc32_value_refuted_zero_table (h 0 1 0 1 1 (byteF [0]) (fun _ => 0) (by decide))

/-- The control (ii): under htab (zlib's table at cap 1), the green claim's instance returns the spec's 0xd202ef8d. -/
example : Triple (RegionAt 0 1 (byteF [0]) ∗ RegionAt 1 256 (fun a => (zTab.getD (a - 1).toNat 0 : Int))) (eCrcV1 0 0 1 1)
    (PostCV 0 1 1 (byteF [0]) (fun a => (zTab.getD (a - 1).toNat 0 : Int)) (BitVec.ofNat 64 0xd202ef8d)) := by
  rw [← spec0]
  exact crc32_v1_value 0 1 0 1 1 _ _ (by decide) (fun j _ => by simp)

end Brownfield.CRR

#print axioms Brownfield.CRR.zrun
#print axioms Brownfield.CRR.crc32_value_refuted_zero_table
#print axioms Brownfield.CRR.value_notab_false
