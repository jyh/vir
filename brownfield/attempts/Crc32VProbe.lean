/-
  STATUS-vir row 556, PROBE (not a verdict): step crc32_z_V1's value blocks 2 (the pre-conditioning), 7 (one round) and 8 (the
  post-conditioning) on the VALUE stepper (vstepV plus row 555's table-load step) and stop at each jump, so the stepped forms of the
  crc slot and the retval slot are read from the build's own output before GreenCrc32V.lean is written. Each theorem ends at the
  invariant goal `<stepped slot> = 0#64` with `done`, so each is an expected red; the goal printed is the reading.
-/
import Brownfield.GreenCrc32
import Brownfield.StepperV
import Brownfield.CrcSpec

namespace Brownfield.CVP
open VIRC VIRL1 VIRL2
open Brownfield.CR (FatC FatC_subst sC goC jC and255 bv)

def PostCV (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64) : Atom₂ → Assn :=
  fun v σ => v = bv R ∧ (RegionAt b Lb fb ∗ RegionAt t 256 ft) σ

def TCV (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatC (sC k c l rv ca la o b t)) (PostCV b t Lb fb ft R)

macro "vstepCV" : tactic => `(tactic| first | vstepV | (refine ldR rfl (and255 _) ?_))
syntax "vrunCV " ident : tactic
macro_rules
  | `(tactic| vrunCV $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepCV; try vnorm $h))))

variable (b t : Int) (Lb : Nat) (fb ft : Int → Int) (R : BitVec 64)

/-- Block 7, one round: the crc slot after the round. -/
theorem p7 (c l rv ca la : BitVec 64) (o : Int) (ho : 0 ≤ o) (hoL : o < Lb) (hla : 1 ≤ la.toNat)
    (H : ∀ (c l rv ca la : BitVec 64) (o : Int), ca = 0#64 → TCV b t Lb fb ft R 6 c l rv ca la o) :
    TCV b t Lb fb ft R 7 c l rv ca la o := by
  unfold TCV; refine goC 7 rfl rfl rfl ?_; vrunCV FatC_subst
  refine jC (H _ _ _ _ _ _ ?_) rfl rfl
  done

/-- Block 2, the pre-conditioning: the crc slot entering the loop. -/
theorem p2 (c l rv ca la : BitVec 64) (o : Int)
    (H : ∀ (c l rv ca la : BitVec 64) (o : Int), ca = 0#64 → TCV b t Lb fb ft R 3 c l rv ca la o) :
    TCV b t Lb fb ft R 2 c l rv ca la o := by
  unfold TCV; refine goC 2 rfl rfl rfl ?_; vrunCV FatC_subst
  refine jC (H _ _ _ _ _ _ ?_) rfl rfl
  done

/-- Block 8, the post-conditioning: the retval slot. -/
theorem p8 (c l rv ca la : BitVec 64) (o : Int)
    (H : ∀ (c l rv ca la : BitVec 64) (o : Int), rv = 0#64 → TCV b t Lb fb ft R 9 c l rv ca la o) :
    TCV b t Lb fb ft R 8 c l rv ca la o := by
  unfold TCV; refine goC 8 rfl rfl rfl ?_; vrunCV FatC_subst
  refine jC (H _ _ _ _ _ _ ?_) rfl rfl
  done

end Brownfield.CVP
