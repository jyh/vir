/-
  STATUS-vir row 803 (PREDICTIONS-READBACK-T): reading a final store's cells back from the CPU, after G_mem
  (Brownfield/S2B/ComposeMemT.lean). Generic; names no program.
  - `readback_cell`: at a done state that R3 relates to the CPU, with the final store's memory relation to the word memory,
    the regions kept (σ'.R = σ.R) and the start store's live cells covered by the layout's `live`, every cell of the FINAL
    store reads back as an 8-byte word at its layout address. R3's memory half is `Rep m' mem L.live` (equality at live
    addresses only), so liveness is what the region equation and `hlive` supply.
  - `regionAt_right_cell`: in `(σq ⊎ σf)` with `(P ∗ RegionAt b Lb fb) σq`, the right region's entry and its cell b + i.
-/
import Brownfield.S2B.ComposeMemT

namespace S3.B.G
open VIRC VIRL1 VIRL2 X86

/-- **readback_cell.** A cell of the final store σ' reads back from the CPU's memory at its layout address. -/
theorem readback_cell {C : Ctx3} {p : Program} {L : Lay3} {ws : List W} {m' : WMem} {s : Cpu} {lay : Int → W}
    {σ σ' : VIRL2.Store} (hR3 : R3 C p L (.done ws, m') s) (hm : MemRel lay σ' m') (hRR : σ'.R = σ.R)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {q : Int} {n : Nat} (hq : σ'.R.lookup q = some n)
    {i : Nat} (hi : i < n) {v : Int} (hv : σ'.H.lookup (q + (i : Int)) = some v) :
    s.mem.readN (cellAddr (lay q) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 v := by
  simp only [R3] at hR3
  obtain ⟨-, ⟨-, -, -, hrep⟩, -, -⟩ := hR3
  have hq0 : σ.R.lookup q = some n := by rw [← hRR]; exact hq
  rw [hrep _ (hlive _ ⟨q, n, i, hq0, hi, rfl⟩)]
  exact hm q n hq i hi v hv

/-- **regionAt_right_cell.** The right region of a `∗`, inside a union with a frame: its entry, and its cell b + i. -/
theorem regionAt_right_cell {P : Assn} {b : Int} {Lb : Nat} {fb : Int → Int} {σq σf : VIRL2.Store}
    (hP : (P ∗ RegionAt b Lb fb) σq) {i : Nat} (hi : i < Lb) :
    (σq ⊎ σf).R.lookup b = some Lb ∧ (σq ⊎ σf).H.lookup (b + (i : Int)) = some (fb (b + (i : Int))) := by
  obtain ⟨σ1, σ2, ⟨hdH, hdR⟩, rfl, -, h2⟩ := hP
  have hin : Store.InRegion (b + (i : Int)) b Lb := ⟨by omega, by omega⟩
  have hH2 : σ2.H.lookup (b + (i : Int)) = some (fb (b + (i : Int))) := by rw [h2.2, if_pos hin]
  have hmH : (b + (i : Int)) ∈ σ2.H := Finmap.mem_iff.2 ⟨_, hH2⟩
  have hmR : b ∈ σ2.R := by rw [h2.1, Finmap.mem_singleton]
  constructor
  · show ((σ1.R ∪ σ2.R) ∪ σf.R).lookup b = some Lb
    rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inr hmR)),
      Finmap.lookup_union_right (fun h => hdR b h hmR), h2.1, Finmap.lookup_singleton_eq]
  · show ((σ1.H ∪ σ2.H) ∪ σf.H).lookup (b + (i : Int)) = some (fb (b + (i : Int)))
    rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inr hmH)),
      Finmap.lookup_union_right (fun h => hdH _ h hmH), hH2]

end S3.B.G

#print axioms S3.B.G.readback_cell
#print axioms S3.B.G.regionAt_right_cell
