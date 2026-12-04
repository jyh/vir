/- Row 672 (O95, L3): the RED control for probes/L3Wit2.lean. The refusing world fwR (the frame's topic 1, whose ACL cell holds
   0) asked to EMIT. Expected: exactly ONE error, the `decide` of `red_refuse_emits` proving its proposition false. -/
import VIRL3

namespace VIRL3.W672R
open VIRL1 VIRL2 VIRL3

def g0 : Int → Int := fun a => if a = 67 then 1 else if a = 83 then 1 else 0
def fr : Int → Int := fun a =>
  if a = 0 then 24 else if a = 3 then 49 else if a = 4 then 71 else if a = 5 then 83 else if a = 6 then 77 else 0
def frR : Int → Int := fun a => if a = 11 then 1 else fr a
def g0c : Int → Int := fun a => if 0 ≤ a ∧ a < 0 + ((87 : Nat) : Int) then g0 a else (fun _ => 0) a
def fwR : Int → Int := fun a => if 0 ≤ a ∧ a < 0 + ((67 : Nat) : Int) then frR a else g0c a

theorem red_refuse_emits : Emits fwR 0 := by
  unfold Emits; decide

end VIRL3.W672R
