/-
  STATUS-vir row 822: the reds for Brownfield/RefuteUnescW.lean (PREDICTIONS-UNESC-W-R, WR1–WR5), written BEFORE either file's
  build. Each `example` is a claim the instruments must REFUSE, with exactly one error, at its `decide`. The heavy runs are the
  green's own TRUE facts (`vuW1_v`, `fxW1_v`): WR1 and WR2 change only the small half (card big-decide-split); WR3's run is
  10 steps. DECLARED: under --in-tag the caller's pointer array holds TAGS, not addresses, so the program is not byte-for-byte
  sudo's caller.
-/
import Brownfield.RefuteUnescW

namespace Brownfield.SRW
open VIRC VIRL1 VIRL2
open Brownfield.SR (idx)
open Brownfield.UWJ (e_vu e_fx)

-- WR1: the location is read (1.9.5p1's stuck load on W1 claimed at s1[4], not s1[3]).
example : verdict (runIR 4000 (.run (lowerT (eW e_vu bNW1 b1W1 b2W1 bCW1)) [] [],
    wst4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1)) = (true, false, some (b1W1, 4)) := by
  rw [vuW1_v]; decide

-- WR2: the run is read (1.9.5p2, the fix, claimed stuck on W1 at the CVE's cell).
example : verdict (runIR 4000 (.run (lowerT (eW e_fx bNW1 b1W1 b2W1 bCW1)) [] [],
    wst4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1)) = (true, false, some (b1W1, 3)) := by
  rw [fxW1_v]; decide

-- WR3: the fuel binds (1.9.5p1 on W1 with fuel 10: still running, so not stuck).
example : stuckB (runIR 10 (.run (lowerT (eW e_vu bNW1 b1W1 b2W1 bCW1)) [] [],
    wst4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1)) = true := by
  decide +kernel

-- WR4: the bytes check reads the bytes (W1's s1 writes against a region holding 5d, not 5c, at cell 1).
example : ∀ i < s1W1.length, updP b1W1 (fun _ => 0) (idx 0 s1W1) (b1W1 + i) = byteAt b1W1 [97, 93, 0] (b1W1 + i) := by
  decide

-- WR5: the base check reads the store (W1's s1 claimed at cap 4, one past NewArgv's end).
example : Store.nextBase (regB tagsW1 bNW1 Store.empty) = 4 := by decide +kernel

end Brownfield.SRW
