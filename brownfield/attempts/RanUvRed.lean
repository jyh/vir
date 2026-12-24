/-
  row 1075: the reds for S2B/RanUv.lean (PREDICTIONS-S4-SUDO-RAN-FIXED, RF6). Each must be REFUSED, with one error of its own.
-/
import Brownfield.S2B.RanUv

namespace Brownfield.UVR
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE
open Brownfield.S2BRan (Called cpu0)
open Brownfield.S2BRanV (PR p2_ran p2_ran_closed p2_ran_null)
open Brownfield

-- UVR1: what the OLD loop's code leaves on this call (0, 97), said of the fixed one's.
example : ∃ n, (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200120000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001008 8 = 97 ∧
    (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001010 8 = cpu0.mem.readN 0x200300001010 8 :=
  p2_ran_closed

-- UVR2: the answer `user_args` for the call that returns NULL.
example : ∃ n, (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200120000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200300001000 8 = 92 ∧ (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200300001008 8 = cpu0.mem.readN 0x200300001008 8 :=
  p2_ran_null

-- UVR3: `user_args` of no cell, with a `size` of 0: a run that is safe, and the theorem does not have it.
example (s : X86.Cpu) (h : Called [92, 0, 97, 0] 0 0x500000 s) : ∃ n, (X86.runP (PR S2BRan.S4.ilen 0 1) n s).stopped = false := by
  obtain ⟨n, h1, -⟩ := p2_ran S2BRan.S4.ilen_ok 0 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 0
    (by decide)
    (by decide) [92, 32] true (by decide) (.inr ⟨by decide, by decide⟩) (by decide) h
  exact ⟨n, h1⟩

end Brownfield.UVR
