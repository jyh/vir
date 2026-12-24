/-
  Row 1113, the reds of PREDICTIONS-SUDO-SHORT (SS8): five mutants in one elaboration, one namespace each. EACH STATEMENT IS FALSE, AND A GREEN THEOREM SAYS SO: the name behind "FALSE BY", all in Brownfield/S2B/SudoShortOnly.lean. A red here is then more than "this proof term does not fit": no proof exists.
  - R1, a text said to be SHORTER than the cells it was read from; the proof hands over `p1Out_le`, which says "no longer". FALSE BY `Brownfield.SP1.text_lt_false`.
  - R2, `\` NUL `a` NUL in two cells without checks: back, and the cell behind the buffer said to hold its pattern still. FALSE BY `short_kept_false`.
  - R3, the same call with checks: back, with the status of a normal return. FALSE BY `short_chk_ok_false`.
  - R4, the same input in FOUR cells, where the text fits, without checks: back, and the fourth cell said to hold a NUL, as if a byte had been written behind the text. FALSE BY `fit_cell_false`.
  - R5, the same with checks: back, with the status FAULT, as where the text does not fit. FALSE BY `fit_fault_false`.
  Predicted: `saltbuild EXIT=1`, five errors, one in each mutant, at the lines that PREDICTIONS-SUDO-SHORT names, none a timeout.
-/
import Brownfield.S2B.SudoShortOnly

namespace Brownfield.R1113.R1
open Brownfield.SP1

/- MUTANT: a text is said to be shorter than the cells it was read from. -/
theorem text_lt : ∀ (l : List Nat) (k : Nat) (S : List Nat), p1Out l k = some S → S.length < l.length := by
  intro l k S h
  exact p1Out_le l k S h

end Brownfield.R1113.R1

namespace Brownfield.R1113.R2
open VIRC Brownfield.S2BSudoS

/- MUTANT: the cell behind the buffer of two cells said to hold its pattern still after the run without checks. -/
theorem short_kept : ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).rip = 0x500000) ∧
    (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001010 8 = 0x77 := by
  obtain ⟨⟨n, ⟨a1, a2, -⟩, -, a3⟩, -⟩ := p1_closed_short_pair
  exact ⟨n, ⟨a1, a2⟩, a3⟩

end Brownfield.R1113.R2

namespace Brownfield.R1113.R3
open VIRC Brownfield.S2BSudoS

/- MUTANT: the run WITH checks, in two cells, said to come back with the status of a normal return, 0. -/
theorem short_chk_ok : ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200130000000 8 = 0 := by
  obtain ⟨-, n, ⟨b1, b2, -⟩, b3, -⟩ := p1_closed_short_pair
  exact ⟨n, ⟨b1, b2⟩, b3⟩

end Brownfield.R1113.R3

namespace Brownfield.R1113.R4
open VIRC Brownfield.S2BSudoS
open Brownfield.S2BRan (cpu0)

/- MUTANT: the text fits its four cells, and the fourth cell, behind the text, is said to hold a NUL after the run without checks. -/
theorem fit_cell : ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000) ∧
    (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001018 8 = 0 := by
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, a3⟩, -⟩ := p1_closed_fit_pair
  exact ⟨n, ⟨a1, a2⟩, a3⟩

end Brownfield.R1113.R4

namespace Brownfield.R1113.R5
open VIRC Brownfield.S2BSudoS
open Brownfield.S2BRan (cpu0)

/- MUTANT: the text fits its four cells, and the run WITH checks is said to come back with the status FAULT, 1. -/
theorem fit_fault : ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200130000000 8 = 1 := by
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b3, -⟩ := p1_closed_fit_pair
  exact ⟨n, ⟨b1, b2⟩, b3⟩

end Brownfield.R1113.R5
