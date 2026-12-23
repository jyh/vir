/- RED CONTROLS for Brownfield/DnVersionsM2V112.lean (STATUS-vir row 880; PREDICTIONS-MUSL-M2-VERSIONS-V112). Each applies the
  spec-level versions theorem `dnSpecM2_of_dnSpec` OUTSIDE its domain, its other premise (src ≤ end) true: the domain premise
  (the last argument) is the one that fails, ONE error each. VL1 X4 (a pointer forward), VL2 X1 (v1.1.2's counter runs out),
  VL3 mK (past v1.1.2's clamp; the decision is the green `clamp_outside`'s, so the failing `decide` is the small
  `false = true`). Written by hand. -/
import Brownfield.DnVersionsM2V112

namespace Brownfield.DNV.M2V.RedV
open Brownfield.DNV.M2 (mX4)

/-- VL1: X4, space 10 (v1.1.2 returns "a" through a pointer forward). -/
example := DNS.dnSpecM2_of_dnSpec mX4 mX4.length 0 10 (by omega) (by decide +kernel)

/-- VL2: X1, space 10 (every pointer points back; v1.1.2's counter runs out). -/
example := DNS.dnSpecM2_of_dnSpec mX1 mX1.length 0 10 (by omega) (by decide +kernel)

/-- VL3: mK, space 300 (no pointer; the fourth label passes v1.1.2's clamp of 254 but not M2's 256). -/
example := DNS.dnSpecM2_of_dnSpec mK mK.length 0 300 (by omega) (by rw [clamp_outside.2.1]; decide)

end Brownfield.DNV.M2V.RedV
