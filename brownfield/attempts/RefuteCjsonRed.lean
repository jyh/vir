/-
  row 919: the reds for Brownfield/RefuteCjson.lean (PREDICTIONS-CJSON-0A-R, RR1 to RR6), written BEFORE either file is built. Each `example` is a claim that must be
  REFUSED, with one error, at its `decide`. The heavy runs are the green file's own true facts; only the small side is changed. RR3's run is 10 steps.
-/
import Brownfield.RefuteCjson

namespace Brownfield.CJR
open VIRC VIRL1 VIRL2
open Brownfield.SR (idx)
open Brownfield.SRW (byteAt updP verdict)
open Brownfield.CJW

-- RR1: the cell is read (the C's own offset, 4, claimed for the open comment; the term's probe is at 3).
example : verdict (runIR 4000 (.run (lowerT eJ) [] [], wst1 jsonD2)) = (true, false, some (0, 4)) := by
  rw [v_D2]; decide

-- RR2: the run is read (the string that ends in a backslash claimed to finish).
example : verdict (runIR 4000 (.run (lowerT eJ) [] [], wst1 jsonD1)) = (false, true, none) := by
  rw [v_D1]; decide

-- RR3: the fuel binds (10 steps: still running, so not stuck).
example : stuckB (runIR 10 (.run (lowerT eJ) [] [], wst1 jsonD1)) = true := by
  decide +kernel

-- RR4: the cells behind the new NUL are read (the last closing brace claimed cleared).
example : endCells 10 (runIR 8000 (.run (lowerT eJ) [] [], wst1 jsonD3)) =
    some [some 123, some 34, some 97, some 34, some 58, some 49, some 125, some 0, some 0, some 0] := by
  rw [v_D3]; decide +kernel

-- RR5: the SPEC is read (the comment of three bytes claimed not closed).
example : CJM.minify sD4 = none := by decide +kernel

-- RR6: the bytes check reads the bytes (jsonD1's writes against a region that holds 93, not 92, at cell 1).
example : ∀ i < jsonD1.length, updP 0 (fun _ => 0) (idx 0 jsonD1) (0 + i) = byteAt 0 [34, 93, 0] (0 + i) := by
  decide

end Brownfield.CJR
