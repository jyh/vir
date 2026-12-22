/-
  row 1112, the reds of PREDICTIONS-CARES-SHORT (SY6): three mutants in one elaboration.
  - R1, `wn_end` for a run that ends in a fault. Red at 15, unsolved goals: such a run has met one.
  - R2, the reading with the buffer's ADDRESS taken for a length. Red at 33, the kernel's refusal.
  - R3, `wvu_closed_short` with the first cell behind the buffer said to hold its pattern still. Red at 46, a type mismatch at `hc 1`.
  - R4 (row 1114), `wv_overflow_pair`'s unchecked run said to be back with the stack pointer of the START. Red at 59, a type mismatch. Predicted: `saltbuild EXIT=1`, four errors, at these four lines (three before row 1114), none a timeout.
-/
import Brownfield.S2B.CaresShort

namespace Brownfield.R1112.R1
open VIRC X86 S3

/-- MUTANT: the run ends in a fault. -/
theorem wn_end {tbl : Table} {n : Nat} {X : WSt × WMem} {m : WMem} (h : WN tbl n X (.fault, m)) :
    ∀ j W₁, WN tbl j X W₁ → W₁.1 ≠ .fault := by
  intro j W₁ hj
  obtain ⟨-, hr⟩ := VIRC.WN.det_stuck h (show stepW tbl (.fault, m) = none from rfl) hj
  obtain ⟨w, m₁⟩ := W₁
  intro e
  have e' : w = .fault := e
  subst e'
  have h2 := (VIRC.WN.from_stopped hr (show stepW tbl (.fault, m₁) = none from rfl)).2
  cases h2

end Brownfield.R1112.R1

namespace Brownfield.R1112.R2
open VIRC VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.LB

/- MUTANT: the third word of the call, the buffer's address, is taken for a length. -/
set_option maxRecDepth 200000 in
theorem ev_blind_main : okM sigEv (lower2T Γw eTyW []).1 [.any, .len, .len, .len] [.any] = true := by by_kernel

end Brownfield.R1112.R2

namespace Brownfield.R1112.R3
open VIRC Brownfield.S2BRanS
open Brownfield.S2BRanE (encDot)
open Brownfield.S2BRanH (PRu)

/- MUTANT: the first cell behind the buffer said to hold its pattern still. -/
theorem kept : ∃ n, (X86.runP (PRu S2BRan.S4.ilen) n cpuE).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001008 8 = 0xA5A5A5A5A5A5A5A5 := by
  obtain ⟨n, ⟨-, h2, -⟩, h4, h5, hc, hB, -, -⟩ := wvu_ran S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 1 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledE
  rw [encDot] at hc
  exact ⟨n, h2, hc 1 (by decide)⟩

end Brownfield.R1112.R3

namespace Brownfield.R1112.R4
open VIRC Brownfield.S2BRanS
open Brownfield.S2BRanE (encDot)
open Brownfield.S2BRanH (PRu)

/- MUTANT (row 1114): the unchecked run of the pair said to be back with the stack pointer that the START has, 0x2001100FFFF8. -/
theorem back : ∃ n, (X86.runP (PRu S2BRan.S4.ilen) n cpuE).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).regs.get .rsp = 0x2001100FFFF8 := by
  have hl : 1 < (Brownfield.CS.enc [92, 46]).1.length := by rw [encDot]; decide
  obtain ⟨⟨n, ⟨-, h2, h3⟩, -⟩, -⟩ := wv_overflow_pair S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 1 (by decide) hl (by decide) calledE
  exact ⟨n, h2, h3⟩

end Brownfield.R1112.R4
