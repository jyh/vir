/- Row 684 (O95, L5): the RED control for probes/L5Wit4.lean. R5_frame₅ asked at a world whose sender cell (p + 7) holds 4,
   outside R4₅'s range 0 ≤ SvA < 4. Expected: exactly ONE error, at the `decide` for `SvA f 0 < 4`. -/
import VIRL5

namespace VIRL5.W684FR
open VIRL1 VIRL2 VIRL3 VIRL5

def f4 : Int → Int := fun a => if a = 7 then 4 else 0

theorem red_R5_frame₅ : Triple₅ (RegionAt 0 87 f4 ∗ Assn.emp) (F₅.subst 0 (.const (.cap 0)))
    (fun v qs => (fun σ => v = .const (.cap 0) ∧ qs = [] ∧ RegionAt 0 87 (postF f4 0) σ) ∗ Assn.emp) :=
  R5_frame₅ Assn.emp (by decide) (by decide) (by decide) (by decide)

end VIRL5.W684FR

#print axioms VIRL5.W684FR.red_R5_frame₅
