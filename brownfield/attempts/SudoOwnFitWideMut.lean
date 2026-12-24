/-
  RED of row 1134 (PREDICTIONS-SUDO-OWN-FIT-WIDE): the half without checks of `p1_own_fit_wide` with ONE CELL MORE than `p1u_ran` takes (M = 2^20 + 1). The red shows where the range of the green theorem ends; it does not show that the cell is written.
-/
import Brownfield.S2B.SudoOwnFitWide

namespace Brownfield.S2BSudoF
open VIRC
open Brownfield.SP1 (p1Out hitsBug)
open Brownfield.S2BRan (Called)
open Brownfield.S2BSudoS (cpuT p1u_ran)
open Brownfield

/-- The MUTANT: 2^20 + 1 cells behind the buffer. -/
theorem p1_own_fit_wideMut :
    ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).regs.get .rsp = 0x200110100000) ∧
      ∀ i : Nat, 2 ≤ i → i < 2 + (2 ^ 20 + 1) → (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = cpuF.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  have e : max 2 ([0, 32] : List Nat).length + (2 ^ 20 + 1) = 2 + (2 ^ 20 + 1) := by decide
  obtain ⟨n, hb, -, -, -, -, hB, -, -⟩ := p1u_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 0, 0] (by decide) (by decide) 2 (by decide) (by decide) (2 ^ 20 + 1) (by decide) (by decide) [0, 32] textF (by decide) calledF
  exact ⟨n, hb, fun i h1 h2 => hB i h1 (Nat.lt_of_lt_of_eq h2 e.symm)⟩

end Brownfield.S2BSudoF
