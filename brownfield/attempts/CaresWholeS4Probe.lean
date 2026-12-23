/- STATUS-vir row 792 S4 PROBE 12 (never a proof): the exact tail. Block 52 (buflen := q, the 255-byte test) with
  max_udp_size = 0, stepped to its ite; block 54 (*buflenp := buflen, *bufp := 1, retval := 0) stepped to its jump.
  trace_state at each stop, then sorry. -/
import Brownfield.GreenCaresWholeJS3c2d

namespace Brownfield.WJP12
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst)
open Brownfield.SL (not_dec_true)
open Brownfield.SU (put dec_false)

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)

theorem w52_probe12 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int)
    (hu : s_max_udp_size_addr = 0#32) (hq0 : 0 ≤ q) (hq : q < 2 ^ 63) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 52 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 q s_name_addr s_p s_48 s_65 gC gB gL := by
  unfold TWV; refine goWj 52 rfl rfl rfl ?_; vrunVWS FatWj_subst
  trace_state
  sorry

theorem w54_probe12 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 54 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  unfold TWV; refine goWj 54 rfl rfl rfl ?_; vrunVW FatWj_subst
  trace_state
  sorry

end

end Brownfield.WJP12
