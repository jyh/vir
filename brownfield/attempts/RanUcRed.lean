/-
  row 1077 (PREDICTIONS-SUDO-P1-CHECKED, OC6): the reds for S2B/RanUc.lean. Each must be REFUSED, with one error of its own. Pinned before any build of them: three errors, at 14 (a type mismatch at the term), at 20 (`rfl`: the two sides are not the same
  by definition, or the heartbeat limit on the way there) and at 26 (`decide`: false).
-/
import Brownfield.S2B.RanUc

namespace Brownfield.RUR
open VIRC VIRL1 VIRL2 Brownfield.S2BE
open Brownfield.S2BRan (base cpu0 called0)
open Brownfield.S2BRanC (PR p1c_ran p1c_closed_fault low_origchk)
open Brownfield.SP1 (p1Out)
-- RUR1: a normal return for the call with k = 2, the true number of arguments.
example : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN (cellAddr 0x200300001000 4) 8 = cpu0.mem.readN (cellAddr 0x200300001000 4) 8 :=
  p1c_closed_fault

-- RUR2: the program WITHOUT the checks in the place of the one with them.
example (size k : Int) : S3.lower3B false S2BRan.S4.ilen (S2BRanV.S4E.low "origchk" size k).2 (S2BRanV.S4E.low "origchk" size k).1 base = PR S2BRan.S4.ilen size k := by
  rw [low_origchk]
  -- the proof of `p1c_prog`, as it is there
  rfl

-- RUR3: the end FAULT said of the call with k = 1, whose text fits (the wrong text, NUL `a` NUL).
example : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 1) n cpu0).mem.readN 0x200130000000 8 = 1 := by
  obtain ⟨n, -, hor, -, -, -⟩ := p1c_ran S2BRan.S4.ilen_ok 4 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) (by decide) called0
  rcases hor with ⟨S, hS, -⟩ | ⟨-, h4⟩
  · exact absurd (hS.symm.trans (show p1Out [92, 0, 97, 0] (BitVec.ofInt 64 1).toNat = none by decide)) (by simp)
  · exact ⟨n, h4⟩

end Brownfield.RUR
