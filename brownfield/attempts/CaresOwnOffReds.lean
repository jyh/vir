/-
  Row 1122, the reds of PREDICTIONS-CARES-OWN-2 (OX7): seven mutants in one elaboration, one namespace each. EACH STATEMENT IS FALSE, AND A GREEN THEOREM SAYS SO: the name behind "FALSE BY". A red here is then more than "this proof term does not fit": no proof exists.
  - R1, on the bug the bytes said to FIT the count. FALSE BY `Brownfield.CR.fits_false`.
  - R2, on the bug the last byte said to be a '.'. FALSE BY `Brownfield.CR.last_dot_false`.
  - R3, OFF the bug the bytes said to be more than the count; the proof hands `enc_le` to omega, so it is red by the sizes and not by the type of a premise (row 1115's R3 was red whatever `enc_gt_iff` said). FALSE BY `Brownfield.CR.off_more_false`.
  - R4, `\.` in two cells without checks: back, and the cell behind the buffer said to hold its pattern still. FALSE BY `own_kept_false`.
  - R5, `\.` in two cells with checks: back, with the status of a normal return. FALSE BY `own_chk_ok_false`.
  - R6, `a` in three cells without checks: back, and the cell behind the buffer said to hold a 0, as on the bug. FALSE BY `off_zero_false`.
  - R7, `a` in three cells with checks: back, with the status FAULT, as on the bug. FALSE BY `off_fault_false`.
  Predicted: `saltbuild EXIT=1`, seven errors, one in each mutant, at the lines that PREDICTIONS-CARES-OWN-2 names, none a timeout.
-/
import Brownfield.S2B.CaresOwnOnly

namespace Brownfield.R1122.R1
open Brownfield.CS (enc)
open Brownfield.CR

/- MUTANT: on the bug the bytes are said to fit the count. -/
theorem own_fits (s : List Nat) (h : endsEscL s) : (enc s).1.length = cntL s := (enc_on s h).1

end Brownfield.R1122.R1

namespace Brownfield.R1122.R2
open Brownfield.CS (enc)
open Brownfield.CR

/- MUTANT: on the bug the last byte is said to be a '.', 46. -/
theorem own_last_dot (s : List Nat) (h : endsEscL s) : lastB (enc s).1 = some 46 := (enc_on s h).2.2

end Brownfield.R1122.R2

namespace Brownfield.R1122.R3
open Brownfield.CS (enc)
open Brownfield.CR

/- MUTANT: OFF the bug the bytes are said to be more than the count. -/
theorem own_off_more (s : List Nat) (h : ¬ endsEscL s) : cntL s < (enc s).1.length := by
  have e := enc_le s h
  omega

end Brownfield.R1122.R3

namespace Brownfield.R1122.R4
open VIRC Brownfield.S2BRanS
open Brownfield.S2BRanH (PRu)

/- MUTANT: the cell behind the buffer of two cells said to hold its pattern still after the run without checks. -/
theorem own_kept : ∃ n, ((X86.runP (PRu S2BRan.S4.ilen) n cpuO).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).rip = 0x500000) ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 := by
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, -, -, -, a6, -⟩, -⟩ := wv_own_closed
  exact ⟨n, ⟨a1, a2⟩, a6⟩

end Brownfield.R1122.R4

namespace Brownfield.R1122.R5
open VIRC Brownfield.S2BRanS

/- MUTANT: the run WITH checks said to come back with the status of a normal return, 0. -/
theorem own_chk_ok : ∃ n, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).rip = 0x500000) ∧
    (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).mem.readN 0x200130000000 8 = 0 := by
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b4, -⟩ := wv_own_closed
  exact ⟨n, ⟨b1, b2⟩, b4⟩

end Brownfield.R1122.R5

namespace Brownfield.R1122.R6
open VIRC Brownfield.S2BRanS
open Brownfield.S2BRanH (PRu)

/- MUTANT: OFF the bug, the cell behind the buffer of three cells said to hold a 0 after the run without checks. -/
theorem off_zero : ∃ n, ((X86.runP (PRu S2BRan.S4.ilen) n cpuN).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuN).rip = 0x500000) ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001018 8 = 0 := by
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, -, -, -, -, a7⟩, -⟩ := wv_own_off_closed
  exact ⟨n, ⟨a1, a2⟩, a7⟩

end Brownfield.R1122.R6

namespace Brownfield.R1122.R7
open VIRC Brownfield.S2BRanS

/- MUTANT: OFF the bug, the run WITH checks said to come back with the status FAULT, 1. -/
theorem off_fault : ∃ n, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).rip = 0x500000) ∧
    (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200130000000 8 = 1 := by
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b4, -⟩ := wv_own_off_closed
  exact ⟨n, ⟨b1, b2⟩, b4⟩

end Brownfield.R1122.R7
