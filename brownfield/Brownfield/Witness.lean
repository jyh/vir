/-
  BROWNFIELD spike, BF6's witness (seat brief §6): for plant_R1 (`i <= n`), n = 16 and a 16-cell `src` whose cells are 7 (in
  0..255, so the green contract holds), the S1 run of T's term reaches a STUCK state, which is S1's one fault state. The step
  bound, 500, was stated before the run: the reference interpreter puts the stuck step at 468. Checked by kernel evaluation
  (`decide`), with no native_decide. The control: the green program on the same input finishes at `done 112` (16 × 7).
-/
import Brownfield.Lift

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- Up to k IR steps; stops at the first state with no step. -/
def runIR : Nat → St × Store → St × Store
  | 0, s => s
  | k + 1, s => match stepIR s with
    | some s' => runIR k s'
    | none => s

/-- A run state with no step: S1's fault (a `done` state is not stuck). -/
def stuckB (s : St × Store) : Bool :=
  match s.1 with
  | .done _ => false
  | .run .. => (stepIR s).isNone

/-- The stuck state is a `load` whose operands evaluate to (cap 0, int 16): the index fault at src[16]. -/
def stuckAtLoad16 (s : St × Store) : Bool :=
  match s.1 with
  | .run (.letOp .load os _) ρ _ =>
      match Opd.evalL ρ os with
      | some [.const (.cap 0), .const (.int 16)] => true
      | _ => false
  | _ => false

def doneInt (s : St × Store) (k : Int) : Bool :=
  match s.1 with
  | .done (.const (.int m)) => decide (m = k)
  | _ => false

/-- A store holding one region at base 0: `len` cells, each `v`. -/
def srcStore (len : Nat) (v : Int) : Store :=
  ⟨Store.fill ∅ 0 v len, (∅ : Finmap (fun _ : Int => Nat)).insert 0 len⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- BF6: the red arm's witness, at S1. -/
theorem r1_witness :
    stuckB (runIR 500 (.run (t_plantR1 0 16) [] [], srcStore 16 7)) = true ∧
    stuckAtLoad16 (runIR 500 (.run (t_plantR1 0 16) [] [], srcStore 16 7)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The control: the green program, same input, finishes with 112. -/
theorem green_same_input : doneInt (runIR 500 (.run (t_sumcopy 0 16) [] [], srcStore 16 7)) 112 = true := by
  decide

/-- The stuck state is a `store` whose first two operands evaluate to (cap 17, int 16): `buf[16]` when `src` holds 17 cells. -/
def stuckAtStore17_16 (s : St × Store) : Bool :=
  match s.1 with
  | .run (.letOp .store os _) ρ _ =>
      match Opd.evalL ρ os with
      | some (.const (.cap 17) :: .const (.int 16) :: _) => true
      | _ => false
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- BF9 (stretch): plant_R2 (clamp 17, line 4) at n = 17, with a 17-cell `src` of 7s (the green contract holds, since 17 ≥ 16).
  The S1 run sticks at the STORE `buf[16]`. T's table puts that store at line 6 (the symptom), while the plant is at line 4 (the
  cause). The step bound 500 was stated before the run (the reference interpreter: step 469). -/
theorem r2_witness :
    stuckB (runIR 500 (.run (t_plantR2 0 17) [] [], srcStore 17 7)) = true ∧
    stuckAtStore17_16 (runIR 500 (.run (t_plantR2 0 17) [] [], srcStore 17 7)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The control for R2: the green program on the same input finishes with 112 (it clamps to 16). -/
theorem green_r2_input : doneInt (runIR 500 (.run (t_sumcopy 0 17) [] [], srcStore 17 7)) 112 = true := by
  decide

end Brownfield

#print axioms Brownfield.r1_witness
#print axioms Brownfield.green_same_input
#print axioms Brownfield.r2_witness
#print axioms Brownfield.green_r2_input
