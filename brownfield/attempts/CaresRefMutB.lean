/-
  STATUS-vir row 709 step 3 (PREDICTIONS-CARES-REFUTE): p1 (c-ares 1.11.0's count and writer) refuted in the term at the census
  witness `\.`, by TLRefute's route as RefuteUnesc runs it. The store `wst bC LqC` (name `\.` NUL at cap 0, a room of LqC zeros
  at cap 3) meets the precondition, and the S1 run of T's `--movechk` term of p1's writer from it STICKS at the probe of q0[2]
  (kernel evaluation, fuel 800); by `s1_nostick` no triple holds, whatever the postcondition. The room is the value of p1's count
  TERM at the same store (CR2); the witness is generated (CaresWit.lean). Controls (CR3): the writer finishes in a room of NeedC
  and in p2's room. CR4: p2's writer sticks in p1's room too, so the fix is in the size. CR5: cares_fixed_safe's statement with
  the room z + 0 is FALSE for both writers.
-/
import Brownfield.RefuteUnesc
import Brownfield.TLRefute
import Brownfield.GreenCaresSafe
import Brownfield.TL_cares_encode_mc
import Brownfield.TL_cares_count_mc
import Brownfield.TL_cares_size_fixed_mc
import Brownfield.CaresWit

namespace Brownfield.CR
open VIRC VIRL1 VIRL2
open Brownfield.SR (pre_of wst byteF refute_of_stuck stuckAt doneB)
open Brownfield.SU (PostU)

/-! ## The writers' terms: S1 accepts each (as TLLift) -/

theorem frag_w1 (a b : Int) : Fragment.ok (raiseT (tl_cares_encode_mc a b)) = true := rfl
theorem lift_w1 (a b : Int) : lowerT (raiseT (tl_cares_encode_mc a b)) = tl_cares_encode_mc a b := rfl
theorem frag_w2 (a b : Int) : Fragment.ok (raiseT (tl_cares_encode_fixed_mc a b)) = true := rfl
theorem lift_w2 (a b : Int) : lowerT (raiseT (tl_cares_encode_fixed_mc a b)) = tl_cares_encode_fixed_mc a b := rfl

/-! ## The precondition at p1's room (RefuteUnesc's pre_of) -/

theorem preQ : (RegionAt 0 bC.length (byteF bC) ∗ RegionAt bC.length LqC (fun _ => 0)) (wst bC LqC) ∧
    Store.WF (wst bC LqC) := pre_of bC LqC (by decide) (by decide) rfl rfl (by decide) (by decide)

/-! ## The kernel runs (fuel 800, pinned in PREDICTIONS-CARES-REFUTE above T's largest step, 659) -/

/-- A run that finished with a `bits 64` whose unsigned value is k. -/
def doneU64 (s : St × Store) (k : Nat) : Bool :=
  match s.1 with
  | .done (.const (.bits .w64 x)) => decide (x.toNat = k)
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- CR1: p1's writer in p1's room (LqC = 2) sticks at the movechk probe of q0[2] (q0 at cap 3), where native writes. -/
theorem p1C : stuckAt bC.length 2 (runIR 800 (.run (tl_cares_encode_mc bC.length 0) [] [], wst bC LqC)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- CR2: the rooms are the size terms' values at the same store: p1's count gives LqC, p2's size gives LpC. -/
theorem roomsC : doneB32L (runIR 800 (.run (tl_cares_count_mc 0) [] [], wst bC LqC)) (LqC + 1) = true ∧
    doneU64 (runIR 800 (.run (tl_cares_size_fixed_mc 0) [] [], wst bC LqC)) LpC = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- CR3: the controls. p2's writer in p2's room and p1's writer in a room of NeedC each finish, returning NeedC. -/
theorem controlsC :
    doneB32L (runIR 800 (.run (tl_cares_encode_fixed_mc bC.length 0) [] [], wst bC LpC)) NeedC = true ∧
    doneB32L (runIR 800 (.run (tl_cares_encode_mc bC.length 0) [] [], wst bC NeedC)) NeedC = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- CR4: p2's writer in p1's room sticks at the same probe. -/
theorem p2C : stuckAt bC.length 2 (runIR 800 (.run (tl_cares_encode_fixed_mc bC.length 0) [] [], wst bC LqC)) = true := by
  decide

/-! ## CR1, CR4: the refutations -/

theorem p1_refuted (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bC.length (byteF bC) ∗ RegionAt bC.length LqC (fun _ => 0))
      (raiseT (tl_cares_encode_mc bC.length 0)) Q :=
  refute_of_stuck (fun a _ c => tl_cares_encode_mc a c) bC.length LqC 0 (byteF bC) (fun _ => 0) (wst bC LqC)
    (frag_w1 _ _) (lift_w1 _ _) preQ.1 preQ.2 800 (Bool.and_eq_true _ _ ▸ p1C).1 Q

theorem p2_refuted_p1room (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bC.length (byteF bC) ∗ RegionAt bC.length LqC (fun _ => 0))
      (raiseT (tl_cares_encode_fixed_mc bC.length 0)) Q :=
  refute_of_stuck (fun a _ c => tl_cares_encode_fixed_mc a c) bC.length LqC 0 (byteF bC) (fun _ => 0) (wst bC LqC)
    (frag_w2 _ _) (lift_w2 _ _) preQ.1 preQ.2 800 (Bool.and_eq_true _ _ ▸ p2C).1 Q

/-! ## CR5: against the green -/

/-- cares_fixed_safe's statement with its room hypothesis `z + k ≤ Lq`, for a writer term t. -/
def CaresRoom (t : Int → Int → Code) (k : Int) : Prop :=
  ∀ (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int), 0 ≤ z → z < (Ln : Int) →
    BitVec.ofInt 8 (fn (name + z)) = 0 → z + k ≤ (Lq : Int) →
    Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) (raiseT (t q0 name)) (PostU name q0 Ln Lq fn)

/-- The statement as proved is this one, for p2's writer at k = 2. -/
example : CaresRoom tl_cares_encode_fixed_mc 2 := fun q0 name z Lq Ln fq fn =>
  Brownfield.CS.cares_fixed_safe q0 name z Lq Ln fq fn

/-- At k = 0 it is FALSE for p1's writer: `\.` meets every hypothesis (z = 2 < 3, name's byte 2 is 0, 2 + 0 ≤ LqC = 2). -/
theorem room0_false_p1 : ¬ CaresRoom tl_cares_encode_mc 0 := fun h =>
  p1_refuted _ (h bC.length 0 zC LqC bC.length (fun _ => 0) (byteF bC) (by decide) (by decide) (by decide) (by decide))

/-- At k = 0 it is FALSE for p2's writer as well: the same store. -/
theorem room0_false_p2 : ¬ CaresRoom tl_cares_encode_fixed_mc 0 := fun h =>
  p2_refuted_p1room _ (h bC.length 0 zC LqC bC.length (fun _ => 0) (byteF bC) (by decide) (by decide) (by decide)
    (by decide))

end Brownfield.CR

#print axioms Brownfield.CR.p1C
#print axioms Brownfield.CR.roomsC
#print axioms Brownfield.CR.controlsC
#print axioms Brownfield.CR.p2C
#print axioms Brownfield.CR.p1_refuted
#print axioms Brownfield.CR.p2_refuted_p1room
#print axioms Brownfield.CR.room0_false_p1
#print axioms Brownfield.CR.room0_false_p2
