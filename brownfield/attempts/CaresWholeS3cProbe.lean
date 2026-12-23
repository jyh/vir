/-
  STATUS-vir row 792 S3c PROBE (a design probe, never a proof: every goal ends in `sorry`): the goal forms at block 7's
  `cmp ult` test and block 8's store under `vrunVW`, with w6 = ofNat 64 i and q = 0, before the loop lemma is written.
-/
import Brownfield.GreenCaresWholeJ

namespace Brownfield.WJP
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst)

set_option linter.unusedVariables false in
example (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
    (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6137 : BitVec 64) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int) (i : Nat) (q : Int) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 7 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen (BitVec.ofNat 64 i) s_w6137 q s_name_addr s_p s_48 s_65 gC gB gL := by
  unfold TWV; refine goWj 7 rfl rfl rfl ?_; vrunVW FatWj_subst
  trace_state
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · trace_state
    refine goWj 8 rfl rfl rfl ?_; vrunVW FatWj_subst
    trace_state
    sorry
  · trace_state
    sorry

set_option linter.unusedVariables false in
example (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
    (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int) (c : Int) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 1 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr (BitVec.ofInt 64 c) s_buflen s_w6 s_w6137 s_q 0 s_p s_48 s_65 gC gB gL := by
  unfold TWV; refine goWj 1 rfl rfl rfl ?_; vnorm FatWj_subst
  trace_state
  sorry

end Brownfield.WJP
