/- Row 671 (O95, L3): the RED control for probes/L3Wit.lean. R5_frame asked at a world whose sender field reads 4 (one past
   the router's NS = 4 senders): R4's premise `SvA f p < 4` is false there. Expected: exactly ONE error, at the second
   `by decide` of `red_R5_frame` (the `SvA fBad 0 < 4` obligation). -/
import VIRL3

namespace VIRL3.W671R
open VIRL1 VIRL2 VIRL3

/-- A world at base 0 whose sender cell (p + 7) holds 4. -/
def fBad : Int → Int := fun a => if a = 7 then 4 else 0

theorem red_R5_frame : Triple (RegionAt 0 87 fBad ∗ RegionAt 87 3 (fun _ => 0)) (closeAt 0 F)
    (fun v => (fun σ => v = .const (.cap 0) ∧ RegionAt 0 87 (postF fBad 0) σ) ∗ RegionAt 87 3 (fun _ => 0)) :=
  R5_frame (p := 0) (f := fBad) _ (by decide) (by decide) (by decide) (by decide)

end VIRL3.W671R
