/-
  STATUS-vir row 548, D6 reds (PREDICTIONS-SUDO-D6-REDS): p1 (sudo 1.9.5p1's loop over k packed arguments) refuted in the term, by
  TLRefute's route as RefuteUnesc runs it. For T's `--movechk` term of p1 over D6, one concrete two-region store meets the
  precondition and the term's S1 run from it STICKS (kernel evaluation, fuel 500); by `s1_nostick` no triple holds, whatever the
  postcondition. The 4-argument term is passed to `refute_of_stuck` with k fixed. The store is RefuteUnesc's `wst` (two allocs,
  then from's bytes by L2's store; the precondition derived by `pre_of`). The witnesses are DI4's, generated (SudoWitD6.lean).
  Controls: p2's D6 term finishes on V1–V3, and p1 on V3. Against the greens: D6 safety's and DV2's statements are FALSE for p1.
-/
import Brownfield.RefuteUnesc
import Brownfield.GreenUnescD6V2
import Brownfield.TL_unesc_packed_mc
import Brownfield.SudoWitD6

namespace Brownfield.SRD
open VIRC VIRL1 VIRL2
open Brownfield.SR (pre_of wst byteF refute_of_stuck stuckAt doneB)
open Brownfield.SU (PostU PostV)
open Brownfield.SD (Args Seg joinS vOfP hOfP)

/-! ## p1's D6 term: S1 accepts it (as TLLift) -/

theorem frag_pp (a b c d : Int) : Fragment.ok (raiseT (tl_unesc_packed_mc a b c d)) = true := rfl
theorem lift_pp (a b c d : Int) : lowerT (raiseT (tl_unesc_packed_mc a b c d)) = tl_unesc_packed_mc a b c d := rfl

/-! ## The precondition at each witness store (RefuteUnesc's pre_of) -/

theorem preV1 : (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length LuV1 (fun _ => 0)) (wst bV1 LuV1) ∧
    Store.WF (wst bV1 LuV1) := pre_of bV1 LuV1 (by decide) (by decide) rfl rfl (by decide) (by decide)
theorem preV2 : (RegionAt 0 bV2.length (byteF bV2) ∗ RegionAt bV2.length LuV2 (fun _ => 0)) (wst bV2 LuV2) ∧
    Store.WF (wst bV2 LuV2) := pre_of bV2 LuV2 (by decide) (by decide) rfl rfl (by decide) (by decide)

/-! ## The kernel runs (fuel 500, pinned in PREDICTIONS-SUDO-D6-REDS above T's largest step, 335) -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DR1: p1 on V2 (`\` NUL `x` NUL `AAAA` NUL, k = 2, size 4): stuck at to's probe of user_args[4] (user_args at cap 9), one past
  its four cells: the write. -/
theorem p1V2 : stuckAt bV2.length 4 (runIR 500 (.run (tl_unesc_packed_mc bV2.length LuV2 0 kV2) [] [], wst bV2 LuV2)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DR2: p1 on V1 (`\` NUL `x` NUL, k = 2, size 4): stuck at the load of from[4], one past from: the read. -/
theorem p1V1 : stuckAt 0 4 (runIR 500 (.run (tl_unesc_packed_mc bV1.length LuV1 0 kV1) [] [], wst bV1 LuV1)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DR3: the controls. p2's D6 term finishes on V1, V2 and V3 from the same stores, and p1 finishes on V3. -/
theorem controls :
    doneB (runIR 500 (.run (tl_unesc_packed_fixed_mc bV1.length LuV1 0 kV1) [] [], wst bV1 LuV1)) = true ∧
    stuckB (runIR 500 (.run (tl_unesc_packed_fixed_mc bV2.length LuV2 0 kV2) [] [], wst bV2 LuV2)) = true ∧
    doneB (runIR 500 (.run (tl_unesc_packed_fixed_mc bV3.length LuV3 0 kV3) [] [], wst bV3 LuV3)) = true ∧
    doneB (runIR 500 (.run (tl_unesc_packed_mc bV3.length LuV3 0 kV3) [] [], wst bV3 LuV3)) = true := by
  decide

/-! ## DR1, DR2: the refutations -/

theorem p1_refuted_V2 (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bV2.length (byteF bV2) ∗ RegionAt bV2.length LuV2 (fun _ => 0))
      (raiseT (tl_unesc_packed_mc bV2.length LuV2 0 kV2)) Q :=
  refute_of_stuck (fun a b c => tl_unesc_packed_mc a b c kV2) bV2.length LuV2 LuV2 (byteF bV2) (fun _ => 0) (wst bV2 LuV2)
    (frag_pp _ _ _ _) (lift_pp _ _ _ _) preV2.1 preV2.2 500 (Bool.and_eq_true _ _ ▸ p1V2).1 Q

theorem p1_refuted_V1 (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length LuV1 (fun _ => 0))
      (raiseT (tl_unesc_packed_mc bV1.length LuV1 0 kV1)) Q :=
  refute_of_stuck (fun a b c => tl_unesc_packed_mc a b c kV1) bV1.length LuV1 LuV1 (byteF bV1) (fun _ => 0) (wst bV1 LuV1)
    (frag_pp _ _ _ _) (lift_pp _ _ _ _) preV1.1 preV1.2 500 (Bool.and_eq_true _ _ ▸ p1V1).1 Q

/-! ## DR4: against the greens -/

/-- D6 safety's statement (unesc_packed_safe's three hypotheses), for a 4-argument term t. -/
def D6Safe (t : Int → Int → Int → Int → Code) : Prop :=
  ∀ (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int), (BitVec.ofInt 64 size).toNat ≤ Lu → BitVec.ofInt 64 k ≠ 0 →
    Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat →
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (raiseT (t ua size fr k)) (PostU fr ua Lf Lu ff)

/-- DV2's statement (unesc_packed_value's four hypotheses), for a 4-argument term t. -/
def D6Value (t : Int → Int → Int → Int → Code) : Prop :=
  ∀ (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int), (BitVec.ofInt 64 size).toNat ≤ Lu →
    (BitVec.ofInt 64 k).toNat = zs.length → zs ≠ [] → Seg fr Lf ff 0 zs →
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (raiseT (t ua size fr k))
      (PostV fr ua Lf Lu ff (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)
        (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat))

/-- The statements as proved are these, for p2's D6 term. -/
example : D6Safe tl_unesc_packed_fixed_mc := fun ua fr size k Lu Lf fu ff =>
  Brownfield.SD.unesc_packed_safe ua fr size k Lu Lf fu ff
example : D6Value tl_unesc_packed_fixed_mc := fun ua fr size k Lu Lf fu ff zs =>
  Brownfield.SD.unesc_packed_value ua fr size k Lu Lf fu ff zs

/-- The one helper: V2's arguments end at zsV2 = [1, 3], each the least zero after the previous end. -/
theorem segV2 : Seg 0 bV2.length (byteF bV2) 0 zsV2 := by
  unfold zsV2
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, ?_, trivial⟩
  · intro j h0 h1
    obtain rfl : j = 0 := by omega
    decide
  · intro j h0 h1
    obtain rfl : j = 2 := by omega
    decide

/-- D6 safety's statement is FALSE for p1: V2 meets hsz (4 ≤ 4), k = 2 ≠ 0 and Args (zeros at 1 and 3). -/
theorem d6safe_false_p1 : ¬ D6Safe tl_unesc_packed_mc := fun h =>
  p1_refuted_V2 _ (h bV2.length 0 LuV2 kV2 LuV2 bV2.length (fun _ => 0) (byteF bV2) (by decide) (by decide)
    (by rw [show (BitVec.ofInt 64 kV2).toNat = 2 by decide]
        exact ⟨1, by decide, by decide, by decide, 3, by decide, by decide, by decide, trivial⟩))

/-- DV2's statement is FALSE for p1: V2 meets hsz, hk (2 = |zsV2|), hne and Seg. -/
theorem d6value_false_p1 : ¬ D6Value tl_unesc_packed_mc := fun h =>
  p1_refuted_V2 _ (h bV2.length 0 LuV2 kV2 LuV2 bV2.length (fun _ => 0) (byteF bV2) zsV2 (by decide) (by decide)
    (by decide) segV2)

end Brownfield.SRD

#print axioms Brownfield.SRD.p1V2
#print axioms Brownfield.SRD.p1V1
#print axioms Brownfield.SRD.controls
#print axioms Brownfield.SRD.p1_refuted_V2
#print axioms Brownfield.SRD.p1_refuted_V1
#print axioms Brownfield.SRD.d6safe_false_p1
#print axioms Brownfield.SRD.d6value_false_p1
