/-
  row 1111 (PREDICTIONS-OVERFLOW, OV4): THE READING OF Brownfield/LenBlind.lean SAYS YES FOR BOTH PROGRAMS, BY THE KERNEL: in the word code of the c-ares 1.11.0 name writer, and in that of the packed loop of sudo 1.9.5p1 for every size and count, no pointer's length reaches a value.
  The signatures are those that attempts/LenSig.lean prints (part 0's joining): what each program's one label is called with, and what it gives.
  What it does NOT say: what the programs write.
-/
import Brownfield.LenBlind
import Brownfield.S2B.RanBehind
import Brownfield.S2B.RanUp

namespace Brownfield.LB
open VIRC VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB

/-- The main code gives what R says, from what τ says. -/
def okM (S : Sig) (main : WCode) (τ R : List Sh) : Bool :=
  match shC S main τ with
  | some r => leL r R
  | none => false

theorem okM_ok {S : Sig} {main : WCode} {τ R : List Sh} (h : okM S main τ R = true) : ∃ r, shC S main τ = some r ∧ leL r R = true := by
  unfold okM at h
  split at h
  · next r hr => exact ⟨r, hr, h⟩
  · cases h

/-- The c-ares writer's one label. -/
def sigEv : Sig := [([.any, .any, .any, .any, .any, .any, .any, .len, .any, .len, .any, .any, .con 0], [.any])]

/-- The packed loop's one label. -/
def sigUp : Sig := [([.any, .any, .any, .any, .any, .any, .any, .any, .len, .any, .len, .con 0], [.con 1, .con 0])]

set_option maxRecDepth 200000 in
theorem ev_blind : okT sigEv (lower2T Γw eTyW []).2 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem ev_blind_main : okM sigEv (lower2T Γw eTyW []).1 [.any, .len, .any, .len] [.any] = true := by by_kernel

set_option maxRecDepth 200000 in
theorem up_blind (size k : Int) : okT sigUp (lower2T Γp (eTyUp size k) []).2 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem up_blind_main (size k : Int) : okM sigUp (lower2T Γp (eTyUp size k) []).1 [.any, .len, .any, .len] [.con 1, .con 0] = true := by by_kernel

end Brownfield.LB

#print axioms Brownfield.LB.ev_blind
#print axioms Brownfield.LB.ev_blind_main
#print axioms Brownfield.LB.up_blind
#print axioms Brownfield.LB.up_blind_main
