/-
  STATUS-vir row 709 step 5: a PROBE (an audit build, counted among step 5's, IT5), AFTER the pin ff2555f: the goal states at
  p1's three len sites, block 14's `len++` (`chk addNsw .w32`), block 16's `len > 63` (`cmp slt .w32`) and block 18's length
  byte (`trunc p8_32`), so the port's three op sites read T's own forms. Nothing here is a proof; each `sorry` marks a probe point.
-/
import Brownfield.GreenCaresP1

namespace Brownfield.CP
open VIRC VIRL1 VIRL2
open Brownfield.SU (PostV put)

section
variable (name q0 : Int) (Ln Lq : Nat) (fn : Int → Int) (v0 : Atom₂) (hU : Int → Int)

theorem probe14 (rv : BitVec 32) (c : Nat) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (hpL : p < (Ln : Int)) :
    TCV name q0 Ln Lq fn v0 hU 14 rv (BitVec.ofNat 32 c) t m p b15 b31 g := by
  unfold TCV; refine goC 14 rfl rfl rfl ?_; vrunV FatC_subst
  trace_state
  sorry

theorem probe16 (rv : BitVec 32) (C : Nat) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (ht0 : 0 ≤ t)
    (htL : t < (Lq : Int)) : TCV name q0 Ln Lq fn v0 hU 16 rv (BitVec.ofNat 32 C) t m p b15 b31 g := by
  unfold TCV; refine goC 16 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · trace_state
    sorry
  · trace_state
    refine goC 18 rfl rfl rfl ?_; vrunV FatC_subst
    trace_state
    sorry

end

end Brownfield.CP
