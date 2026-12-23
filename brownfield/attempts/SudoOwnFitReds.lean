/-
  Row 1129, the reds of PREDICTIONS-SUDO-OWN-FIT (OF5): three mutants in one elaboration, one namespace each. EACH STATEMENT IS FALSE, AND A GREEN THEOREM SAYS SO: the name behind "FALSE BY", all in Brownfield/S2B/SudoOwnFit.lean. A red here is then more than "this proof term does not fit": no proof exists.
  - R1, `\` NUL NUL NUL in two cells without checks: back, and the cell behind the buffer said to hold a NUL, as if a byte had been written there. FALSE BY `own_fit_cell_false`.
  - R2, the same call with checks: back, with the status FAULT, as where a text does not fit. FALSE BY `own_fit_fault_false`.
  - R3, the same call with checks: back, and the first cell of the buffer said to hold the backslash of the right text. FALSE BY `own_fit_right_false`.
  Predicted: `saltbuild EXIT=1`, three errors, one in each mutant, at the lines that PREDICTIONS-SUDO-OWN-FIT names, none a timeout.
-/
import Brownfield.S2B.SudoOwnFit

namespace Brownfield.R1129.R1
open VIRC Brownfield.S2BSudoF

/- MUTANT: the cell behind the buffer of two cells said to hold a NUL after the run without checks. -/
theorem own_fit_cell : ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000) ∧
    (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001010 8 = 0 := by
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, -, -, -, a3⟩, -⟩ := p1_own_fit_pair
  exact ⟨n, ⟨a1, a2⟩, a3⟩

end Brownfield.R1129.R1

namespace Brownfield.R1129.R2
open VIRC Brownfield.S2BSudoF

/- MUTANT: the run WITH checks, in two cells, said to come back with the status FAULT, 1. -/
theorem own_fit_fault : ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200130000000 8 = 1 := by
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b3, -⟩ := p1_own_fit_pair
  exact ⟨n, ⟨b1, b2⟩, b3⟩

end Brownfield.R1129.R2

namespace Brownfield.R1129.R3
open VIRC Brownfield.S2BSudoF

/- MUTANT: the run WITH checks, in two cells, said to leave the backslash of the right text in the first cell of the buffer. -/
theorem own_fit_right : ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001000 8 = 92 := by
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, -, -, b3, -⟩ := p1_own_fit_pair
  exact ⟨n, ⟨b1, b2⟩, b3⟩

end Brownfield.R1129.R3
