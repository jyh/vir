/-
  row 1068: the reds for SudoP1ExactUp.lean, X86UpAny.lean and ClosedBugUp.lean (PREDICTIONS-SUDO-P1-EXACT-UP, XU7). Each must be REFUSED, with one error of its own.
-/
import Brownfield.S2B.ClosedBugUp

namespace Brownfield.UPXR
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SU (bsR put)
open Brownfield.SP1 (p1Out)

-- XUR1: the text with its first byte dropped.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (b : Nat) (S : List Nat) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (hS : p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some (b :: S))
    (hL : (b :: S).length ≤ Lu)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUp size k), σ ⊎ σf) (.ret a, σ')) (hw : Atom.eval a = some w) :
    ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua (S.dropLast ++ [0]) fu)) σq :=
  (Brownfield.S2BXU.p1_typed_any ua fr size k Lu Lf fu ff (b :: S) hk hS hL σ σf hP hd hwf a w σ' hs hw).2

section
open Brownfield.S2BX Brownfield.S2BPB Brownfield.S2BPU
-- XUR2: the right text's first byte, the backslash, in the first cell.
example : ∃ mm, (X86.runP PUp mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 0)) 8 = 92 := by
  obtain ⟨_, mm, _, _, _, _, h, _⟩ := p1u_bug_at
  exact ⟨mm, (h 0 (by decide)).trans (by decide +kernel)⟩
end

-- XUR3: the plain term's claim, with nothing asked of the cells, used for the hardened term.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ) :
    (∀ c, Steps₂ (UPJ.eUpj' ua size fr k, σ) c → ¬ Faults c) ↔ ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu :=
  UPX.p1u_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw

end Brownfield.UPXR
