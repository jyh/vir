/-
  row 1072: the reds for Brownfield/S2B/RanUp.lean (PREDICTIONS-S4-SUDO-RAN, RN5). Each must be REFUSED, with one error of its own.
-/
import Brownfield.S2B.RanUp

namespace Brownfield.S2BRan
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SP1 (p1Out)

-- NR1: a table with an instruction of 16 bytes.
example : ∀ o, 1 ≤ (fun _ : X86.Op => 16) o ∧ (fun _ : X86.Op => 16) o ≤ 15 :=
  fun _ => ⟨(by decide : 1 ≤ 16), (by decide : 16 ≤ 15)⟩

-- NR2: a machine whose fourth argument word says 3 cells, called as one of 4.
example (l : List Nat) (ret0 : W) (s : X86.Cpu) (h : Called l 3 ret0 s) : Called l 4 ret0 s :=
  { h with }

-- NR3: the right text's first byte, a backslash, in the first cell of the closed call.
example : ∃ n, (X86.runP (PR S4.ilen 2 1) n cpu0).mem.readN 0x200300001000 8 = 92 := by
  obtain ⟨n, -, -, h, -, -⟩ := p1_ran_closed
  exact ⟨n, h.trans (by decide)⟩

end Brownfield.S2BRan
