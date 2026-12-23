/-
  STATUS-vir row 843 (S1a), the RED control for Brownfield/DnSpec.lean (PREDICTIONS-DN-S1A, DS4): three examples at the D
  stores whose right side is NOT the native output, one changed value each. Each must fail at its own `decide`, so the green
  file's examples are not vacuous. Small stores only (a false decide on a large term can abort the build, not fail it).
-/
import Brownfield.DnSpec

namespace Brownfield.DNS
open Brownfield.DNW

/-- R1, D2 with the return value off by one (native: 3). -/
example : dnOut msgD2 endD2 srcD2 spaceD2 = (4, [97, 0, 170, 170, 170, 170, 170, 170, 170, 170]) := by decide +kernel

/-- R2, D1 with the label's dot written as 0 (native: 46). -/
example : dnOut msgD1 endD1 srcD1 spaceD1 = (-1, [97, 98, 99, 0]) := by decide +kernel

/-- R3, D3 with the return value 0 (native: -1, the iteration bound). -/
example : dnOut msgD3 endD3 srcD3 spaceD3 = (0, [170, 170, 170, 170, 170, 170, 170, 170, 170, 170]) := by decide +kernel

end Brownfield.DNS
