/-
  row 1076: the reds for S2B/RanArgs.lean. Each must be REFUSED, with one error of its own. Pinned before any build: three errors, at 15 and 22 (`decide`: false) and at 30 (a type mismatch at the term).
-/
import Brownfield.S2B.RanArgs

namespace Brownfield.RAR
open VIRC VIRL1 VIRL2
open Brownfield.S2BRan (cpu0 called0)
open Brownfield.S2BArgs (packed spaced p2_ran_args p2j_ran_args p2j_args_closed)
open Brownfield

-- RAR1: a `size` one less than the bytes that the arguments take. (The loop then returns NULL, and the theorem says `user_args`.)
example : ∃ n, (X86.runP (S2BRanV.PR S2BRan.S4.ilen (3 : Nat) ([[92], [97]] : List (List Nat)).length) n cpu0).rip = 0x500000 := by
  obtain ⟨n, -, h2, -⟩ := p2_ran_args S2BRan.S4.ilen_ok [[92], [97]] (by decide) (by decide) [] (by decide) (by decide) 3 4
    (by decide)
    (by decide) (by decide) (by decide) called0
  exact ⟨n, h2⟩

-- RAR2: an argument with a NUL in it: the same bytes in `from`, called one argument.
example : ∃ n, (X86.runP (S2BRanV.PR S2BRan.S4.ilen (4 : Nat) ([[92, 0, 97]] : List (List Nat)).length) n cpu0).rip = 0x500000 := by
  obtain ⟨n, -, h2, -⟩ := p2_ran_args S2BRan.S4.ilen_ok [[92, 0, 97]] (by decide)
    (by decide)
    [] (by decide) (by decide) 4 4 (by decide) (by decide) (by decide) (by decide) called0
  exact ⟨n, h2⟩

-- RAR3: the closed call with the backslash dropped, as the old loop drops it.
example : ∃ n, (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).rip = 0x500000 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200120000000 8 = 1 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001008 8 = 32 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001010 8 = 97 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001018 8 = 0 :=
  p2j_args_closed

end Brownfield.RAR
