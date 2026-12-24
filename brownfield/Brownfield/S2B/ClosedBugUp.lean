/-
  row 1068 (PREDICTIONS-SUDO-P1-EXACT-UP): THE PLAIN X86 CODE OF sudo 1.9.5p1's LOOP, CALLED ON AN INPUT THAT HITS THE BUG (CVE-2021-3156), with no premise left. It is the loop that s4/ ran, but not the bytes: here every instruction is 15 bytes long and the code starts at another address.
  The store, the layout and the machine are ClosedBug.lean's: `from` is 16 cells, backslash, NUL, "a", NUL and "x" from there on; k = 1; `user_args` is 4 zero cells. The program's facts are X86WitUn.lean's. The right text is backslash, NUL; the code writes NUL, "a", NUL.
-/
import Brownfield.S2B.ClosedBug
import Brownfield.S2B.X86UpAny
import Brownfield.S2B.X86WitUn

namespace Brownfield.S2BPU
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.SU (put)
open Brownfield.S2BX Brownfield.STU Brownfield.S2BPB

/-- The compiled loop ends with `user_args` returned; its cells are those of NUL, "a", NUL over the zeros that were there; and the cells of `from` are as they were. -/
theorem p1u_bug_at :
    ∃ σ' mm, (∃ ws m', S3.R3 CUp PUp layP (.done ws, m') (X86.runP PUp mm cpuP) ∧
      VIRC.B.VRel (lower2T Γp (eTyUp 4 1) []).2 scaleLay σ' upTr (valOf SU.vT) ws ∧
      (∀ i : Nat, i < 4 → (X86.runP PUp mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 ((put pU [0, 97, 0] (fun _ => 0)) (pU + (i : Int)))) ∧
      ∀ i : Nat, i < 16 → (X86.runP PUp mm cpuP).mem.readN (cellAddr (scaleLay pF) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (fF (pF + (i : Int)))) :=
  Brownfield.S2BXU.p1_x86_any_out_reaches pU pF 4 1 4 16 (fun _ => 0) fF [0, 97, 32] (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    σP Store.empty hP (disj_empty σP) wfPu plPu clPu lookFu lookUu (ilen := ilen15) (base := base0) (C := CUp) (p := PUp) (Ly := layP) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesUp needMainUp needTblUp layP_ok hcanonUp retcP stubUp (cpu := cpuP) driver2 rfl live2 (by decide) (by decide)

/-- **At one and the same step** the machine is back at its caller with the status word of a normal return, and `user_args` holds 0, 97, 0. The right text would have 92 in the first cell. -/
theorem p1u_bug_returned : ∃ mm, S3.Returned layP S3.stDone (X86.runP PUp mm cpuP) ∧
    (X86.runP PUp mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 0)) 8 = 0 ∧
    (X86.runP PUp mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 1)) 8 = 97 ∧
    (X86.runP PUp mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 2)) 8 = 0 := by
  obtain ⟨_, mm, _, _, hR, _, h, _⟩ := p1u_bug_at
  simp only [S3.R3] at hR
  exact ⟨mm, hR.1, (h 0 (by decide)).trans (by decide +kernel), (h 1 (by decide)).trans (by decide +kernel), (h 2 (by decide)).trans (by decide +kernel)⟩

end Brownfield.S2BPU

#print axioms Brownfield.S2BPU.p1u_bug_at
#print axioms Brownfield.S2BPU.p1u_bug_returned
