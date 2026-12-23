/-
  STATUS-vir row 841: the reds for Brownfield/RefuteDnExpand.lean (PREDICTIONS-DN-R, DRR1–DRR6), written BEFORE either file's
  build. Each `example` is a claim the instruments must REFUSE, with exactly one error, at its `decide`. The heavy runs are the
  green's own TRUE facts (`v1D1_v`, `v2D1_r`): DRR1, DRR2 and DRR4 change only the small half (card big-decide-split); DRR3's
  run is 10 steps. ASSUMED (B1): end and src are offsets into base's region within its length.
-/
import Brownfield.RefuteDnExpand

namespace Brownfield.DNR
open VIRC VIRL1 VIRL2
open Brownfield.SR (idx)
open Brownfield.SRW (regB byteAt updP verdict)
open Brownfield.DNJ (e_v1 e_v2)
open Brownfield.DNW

-- DRR1: the location is read (v1.1.1's stuck load on D1 claimed at dest's cell 5, not 4).
example : verdict (runIR 4000 (.run (lowerT (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1)) [] [],
    wst2 msgD1 destD1 bBD1 bDD1)) = (true, false, some (bDD1, 5)) := by
  rw [v1D1_v]; decide

-- DRR2: the run is read (v1.1.1 on D1 claimed to FINISH).
example : verdict (runIR 4000 (.run (lowerT (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1)) [] [],
    wst2 msgD1 destD1 bBD1 bDD1)) = (false, true, none) := by
  rw [v1D1_v]; decide

-- DRR3: the fuel binds (v1.1.1 on D1 with fuel 10: still running, so not stuck).
example : stuckB (runIR 10 (.run (lowerT (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1)) [] [],
    wst2 msgD1 destD1 bBD1 bDD1)) = true := by
  decide +kernel

-- DRR4: the returned value is read (v1.1.2 on D1 claimed to return 0, not -1).
example : retOf (runIR 4000 (.run (lowerT (eD (e_v2 endD1 srcD1 spaceD1) bBD1 bDD1)) [] [],
    wst2 msgD1 destD1 bBD1 bDD1)) = some 0 := by
  rw [v2D1_r]; decide

-- DRR5: the bytes check reads the bytes (D1's message writes against a region holding 0x67, not 0x66, at cell 7).
example : ∀ i < msgD1.length, updP bBD1 (fun _ => 0) (idx 0 msgD1) (bBD1 + i) =
    byteAt bBD1 [3, 97, 98, 99, 3, 100, 101, 103, 0] (bBD1 + i) := by
  decide

-- DRR6: the base check reads the store (D1's dest claimed at cap 10, one past the message's end).
example : Store.nextBase (regB msgD1 bBD1 Store.empty) = 10 := by decide +kernel

end Brownfield.DNR
