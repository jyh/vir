/- Row 671 (O95, L4): the RED control for probes/L4Wit.lean. frame₄ asked at an R that READS the lock table (R holds only at
   the empty table), with the same proof of `Stable` that closes the witness's lock-blind R3. Expected: exactly ONE error, at
   the `h` of `red_frame₄`'s stability argument (R at L does not give R at L'). -/
import VIRL4

namespace VIRL4.W671R
open VIRL1 VIRL2 VIRL4

def Rbad : Assn₄ := fun L σ => L = [] ∧ σ = Store.empty

theorem red_frame₄ : Triple₄ I₁ (sep₄ (fun _ σ => σ = Store.empty) Rbad) N1
    (fun v => sep₄ (fun _ _ => ∃ w, v = c4 w) Rbad) :=
  frame₄ (fun _ _ _ _ h => h) N1_S

end VIRL4.W671R
