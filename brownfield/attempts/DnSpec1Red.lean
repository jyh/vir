/-
  STATUS-vir row 860 (P5a), the RED control for Brownfield/DnSpec1.lean (PREDICTIONS-MUSL-ITEM5-P5A): four examples whose
  right side is NOT native, one changed value or one flipped membership each. Each must fail at its own `decide`, so the
  green file's examples are not vacuous, and each clause of the domain is shown able to fail ALONE. Small stores only (a
  false decide on a large term can abort the build, not fail it).
-/
import Brownfield.DnSpec1

namespace Brownfield.DNS
open Brownfield.DNW

/-- R1 (C2), D2 with v1.1.1's return off by one (native: 3). -/
example : dnOut1 msgD2 endD2 srcD2 spaceD2 endD2.toNat = some (4, [97, 0, 170, 170, 170, 170, 170, 170, 170, 170]) := by decide +kernel

/-- R2 (C1, the END clause alone), census T11 stated in the domain (native: BOUND; v1.1.1 ends at its third iteration, the bound is 2). -/
example : dnDom1 [192, 1, 97, 0] 4 0 10 := by decide +kernel

/-- R3 (C1, the COPY clause alone), D1 stated in the domain (native: OVERFLOW; the second label makes 8 cells in 4). -/
example : dnDom1 msgD1 endD1 srcD1 spaceD1 := by decide +kernel

/-- R4 (C3 off the domain), T11's v1.1.1 at fuel end stated equal to v1.1.2's spec (native: 2 against -1). -/
example : dnSpec1 [192, 1, 97, 0] 4 0 10 4 = some (dnSpec [192, 1, 97, 0] 4 0 10) := by decide +kernel

end Brownfield.DNS
