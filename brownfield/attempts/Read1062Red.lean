/-
  row 1062: the reds for attempts/Read1062Probe.lean and for the statements it reads. Each must be REFUSED, with one error of its own. PREDICTED (bf-1412): exactly 3 errors, at lines 16, 24 and 30, each a type mismatch.
-/
import Brownfield.S2B.ClosedBug

namespace Brownfield.R1062R
open VIRC VIRL1 VIRL2 Brownfield
open Brownfield.SU (bsR put)
open Brownfield.SD (Seg joinS)
open Brownfield.SP1

-- RR1: `p1_right_iff` does not itself say what `p1_right_cells_iff` says: the cells behind the text are not free in it.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff g : Int → Int) (zs : List Int) (hz : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) (hseg : Seg fr Lf ff 0 zs)
    (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ) (a : Atom₂) (σ' : Store) (hs : Steps₂ (eUnescPackedP1 ua size fr k, σ) (.ret a, σ'))
    (hr : (RegionAt fr Lf ff ∗ RegionAt ua Lu g) σ') : NoBug fr ff 0 zs ∧ (joinS fr ff 0 zs).length ≤ Lu :=
  (p1_right_iff ua fr size k Lu Lf fu ff zs hz hne hseg σ hσ hw).1 ⟨a, σ', hs, hr⟩

section
open Brownfield.S2BPB Brownfield.S2BXJ Brownfield.LoaderB

-- RR2: `p1_bug_cells` alone does not say that the machine has returned.
example : ∃ mm, S3.Returned layP S3.stDone (X86.runP PUpj mm cpuP) := by
  obtain ⟨mm, h⟩ := p1_bug_cells
  exact ⟨mm, h⟩

-- RR3: a status word that is not the one of a normal return.
example : ∃ mm, S3.Returned layP S3.stRes (X86.runP PUpj mm cpuP) := by
  obtain ⟨_, mm, _, _, hR, _, _⟩ := p1_bug_at
  simp only [S3.R3] at hR
  exact ⟨mm, hR.1⟩

end

end Brownfield.R1062R
