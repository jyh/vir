/-
  STATUS-vir row 709 step 4 CV2: a PROBE (an audit build, counted among CV2's builds), AFTER the pin b228c5c: the goal states at
  block 16's `len > 63` test and block 18's length-byte store, block 31's final zero and return value, and blocks 0–1 (D4), so the
  value lemmas read T's own forms. Nothing here is a proof; each `sorry` marks a probe point.
-/
import Brownfield.GreenCaresV1

namespace Brownfield.CS
open VIRC VIRL1 VIRL2
open Brownfield.SU (PostV put)

section
variable (name q0 : Int) (Ln Lq : Nat) (fn : Int → Int) (v0 : Atom₂) (hU : Int → Int)

theorem probe16 (rv : BitVec 32) (C : Nat) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (ht0 : 0 ≤ t)
    (htL : t < (Lq : Int)) : TCV name q0 Ln Lq fn v0 hU 16 rv (BitVec.ofNat 64 C) t m p b15 b31 g := by
  unfold TCV; refine goC 16 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · trace_state
    sorry
  · trace_state
    refine goC 18 rfl rfl rfl ?_; vrunV FatC_subst
    trace_state
    sorry

theorem probe31 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (htL : t < (Lq : Int)) : TCV name q0 Ln Lq fn v0 hU 31 rv ln t m p b15 b31 g := by
  unfold TCV; refine goC 31 rfl rfl rfl ?_; vrunV FatC_subst
  trace_state
  sorry

theorem probe0 (rv : BitVec 32) (ln : BitVec 64) (g : Int → Int) (h0L : (0 : Int) < Ln) (h1L : (1 : Int) < Ln) :
    TCV name q0 Ln Lq fn v0 hU 0 rv ln 0 0 0 false false g := by
  unfold TCV; refine goC 0 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · trace_state
    refine goC 1 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun hc1 => ?_) (fun hc1 => ?_)
    · trace_state
      sorry
    · sorry
  · sorry

end

end Brownfield.CS
