/-
  Row 1115, the reds of PREDICTIONS-CARES-OWN (OW6): five mutants in one elaboration, one namespace each.
  - R1, on the bug the bytes said to FIT the count. Red at 17, a type mismatch.
  - R2, on the bug the last byte said to be a '.'. Red at 26, a type mismatch.
  - R3, OFF the bug the bytes said to be more than the count. Red at 35, a type mismatch of the argument.
  - R4, `\.` in two cells without checks: the cell behind the buffer said to hold its pattern still. Red at 51, a type mismatch.
  - R5, `\.` in two cells with checks: the status said to be that of a normal return. Red at 65, a type mismatch.
  Predicted: `saltbuild EXIT=1`, five errors, at these five lines, none a timeout.
-/
import Brownfield.S2B.CaresOwn

namespace Brownfield.R1115.R1
open Brownfield.CS (enc)
open Brownfield.CR

/- MUTANT: on the bug the bytes are said to fit the count. -/
theorem own_fits (s : List Nat) (h : endsEscL s) : (enc s).1.length = cntL s := (enc_on s h).1

end Brownfield.R1115.R1

namespace Brownfield.R1115.R2
open Brownfield.CS (enc)
open Brownfield.CR

/- MUTANT: on the bug the last byte is said to be a '.', 46. -/
theorem own_last_dot (s : List Nat) (h : endsEscL s) : lastB (enc s).1 = some 46 := (enc_on s h).2.2

end Brownfield.R1115.R2

namespace Brownfield.R1115.R3
open Brownfield.CS (enc)
open Brownfield.CR

/- MUTANT: OFF the bug the bytes are said to be more than the count. -/
theorem own_off_more (s : List Nat) (h : ¬ endsEscL s) : cntL s < (enc s).1.length := (enc_gt_iff s).2 h

end Brownfield.R1115.R3

namespace Brownfield.R1115.R4
open VIRC Brownfield.S2BRanS
open Brownfield.CR (cntL on_dot cnt_dot)
open Brownfield.S2BRanH (PRu)

/- MUTANT: the cell behind the buffer of two cells said to hold its pattern still after the run without checks. -/
theorem own_kept : ∃ n, (X86.runP (PRu S2BRan.S4.ilen) n cpuO).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 := by
  have hC : S2BRan.Called ([92, 46] ++ 0 :: []) (cntL [92, 46]) 0x500000 cpuO := by
    rw [cnt_dot]
    exact calledO
  obtain ⟨⟨n, ⟨-, h2, -⟩, -, -, -, a5, -⟩, -⟩ := wv_own_size S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot 1 (by decide) (by decide) (by decide) hC
  rw [cnt_dot] at a5
  exact ⟨n, h2, a5⟩

end Brownfield.R1115.R4

namespace Brownfield.R1115.R5
open VIRC Brownfield.S2BRanS
open Brownfield.CR (cntL on_dot cnt_dot)

/- MUTANT: the run WITH checks said to come back with the status of a normal return, 0. -/
theorem own_chk_ok : ∃ n, (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).rip = 0x500000 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).mem.readN 0x200130000000 8 = 0 := by
  have hC : S2BRan.Called ([92, 46] ++ 0 :: []) (cntL [92, 46]) 0x500000 cpuO := by
    rw [cnt_dot]
    exact calledO
  obtain ⟨-, n, ⟨-, h2, -⟩, b2, -⟩ := wv_own_size S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot 1 (by decide) (by decide) (by decide) hC
  exact ⟨n, h2, b2⟩

end Brownfield.R1115.R5
