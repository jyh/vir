/-
  row 1065: the reds for S2B/ClosedBug.lean (PREDICTIONS-SUDO-P1-EXACT-J, Addendum 2). Each must be REFUSED, with one error of its own.
-/
import Brownfield.S2B.ClosedBug

namespace Brownfield.S2BPB
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.S2BXJ (CUpj PUpj)

-- XBR1: the right text's first byte, the backslash, in the first cell.
example : ∃ mm, (X86.runP PUpj mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 0)) 8 = 92 := by
  obtain ⟨_, mm, _, _, _, _, h⟩ := p1_bug_at
  exact ⟨mm, (h 0 (by decide)).trans (by decide +kernel)⟩

-- XBR2: row 704's domain, which this input is outside of.
example : Brownfield.SP1.NoBug pF fF 0 [1] :=
  ⟨by decide +kernel, trivial⟩

end Brownfield.S2BPB
