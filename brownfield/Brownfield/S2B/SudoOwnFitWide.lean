/-
  Row 1134 (PREDICTIONS-SUDO-OWN-FIT-WIDE), the corrections of a non-author read of row 1129: THE CLOSED CALL OF SudoOwnFit.lean, WITH MORE THAN ONE CELL BEHIND THE BUFFER, AND WITH ITS INPUT TIED TO ITS MACHINE.
  - `calledF_input`: the machine `cpuF` is called on the list and at the size that `own_fit_input` speaks of: `packed [[92]] ++ [0, 0]` in `from`, a `user_args` of `(packed [[92]]).length` cells. (`calledF` has the two as literals.)
  - `p1_own_fit_wide`: on `cpuF`, the program compiled without checks and the one compiled with them are back, and each of the 2^20 cells behind the two cells of the buffer holds what it held before the call. `p1_own_fit_pair` says it of ONE cell; this is `p1u_ran` and `p1c_ran` at M = 2^20, the largest M that they take.
  - `p1_own_fit_wide_last`: the range is used at its far end, cell 1048577.
  What it does NOT say: anything of a cell further behind than 2^20 cells, or of any cell that is neither the buffer's nor one of those (the two theorems name the cells of `from` and 512 cells in front of the buffer besides; they are not repeated here); that no cell is WRITTEN (a cell that is written with what it held reads as it was); anything of the reads of the run.
-/
import Brownfield.S2B.SudoOwnFit

namespace Brownfield.S2BSudoF
open VIRC
open Brownfield.SP1 (p1Out hitsBug)
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanC (p1c_ran)
open Brownfield.S2BArgs (packed spaced)
open Brownfield.S2BSudoS (cpuT p1u_ran PRs_none PRc_none)
open Brownfield

/-- The machine `cpuF` is called on the input of `own_fit_input`: the packed argument with two NULs behind it in `from`, and a `user_args` of the size that sudo's caller computes for it. -/
theorem calledF_input : Called (packed [[92]] ++ [0, 0]) (packed [[92]]).length 0x500000 cpuF := by
  rw [own_fit_input.2.1, own_fit_input.2.2.1]
  exact calledF

/-- **`\` NUL NUL NUL, one argument, in TWO cells, on the one machine `cpuF`: the 2^20 cells behind the buffer.** Without checks and with them the machine is back (not stopped, at the caller's address, the stack pointer above the return address), and every cell i of `user_args`'s region with 2 ≤ i < 2 + 2^20 holds what it held before the call. -/
theorem p1_own_fit_wide :
    (∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).regs.get .rsp = 0x200110100000) ∧
      ∀ i : Nat, 2 ≤ i → i < 2 + 2 ^ 20 → (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = cpuF.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
    ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).regs.get .rsp = 0x200110100000) ∧
      ∀ i : Nat, i < 2 ^ 20 → (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (2 + i))) 8 = cpuF.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (2 + i))) 8 := by
  have e : max 2 ([0, 32] : List Nat).length + 2 ^ 20 = 2 + 2 ^ 20 := by decide
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hb, -, -, -, -, hB, -, -⟩ := p1u_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 0, 0] (by decide) (by decide) 2 (by decide) (by decide) (2 ^ 20) (by decide) (by decide) [0, 32] textF (by decide) calledF
    exact ⟨n, hb, fun i h1 h2 => hB i h1 (Nat.lt_of_lt_of_eq h2 e.symm)⟩
  · obtain ⟨n, hb, -, -, -, hB⟩ := p1c_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 0, 0] (by decide) (by decide) (by decide) 2 (by decide) (by decide) (2 ^ 20) (by decide) (by decide) (by decide) calledF
    exact ⟨n, hb, hB⟩

/-- The range is used at its far end: after the run without checks, the last of the 2^20 cells behind the buffer, cell 1048577, holds what it held. -/
theorem p1_own_fit_wide_last :
    ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 1048577)) 8 = cpuF.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 1048577)) 8 := by
  obtain ⟨⟨n, hb, h⟩, -⟩ := p1_own_fit_wide
  exact ⟨n, hb, h 1048577 (by decide) (by decide)⟩

end Brownfield.S2BSudoF

#print axioms Brownfield.S2BSudoF.calledF_input
#print axioms Brownfield.S2BSudoF.p1_own_fit_wide
#print axioms Brownfield.S2BSudoF.p1_own_fit_wide_last
