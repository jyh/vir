/-
  STATUS-vir row 792 S3c-2 PROBE 4 (a design probe, never a proof: every goal ends in `sorry`): block 10 under `vrunVW` from the
  memset's heap `put call (replicate 12 0) g` at q = 0: the forms of the two QID bytes it stores and of byte 2 it reads back.
-/
import Brownfield.GreenCaresWholeJS3c1

namespace Brownfield.WJP4
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst)
open Brownfield.SU (put)

set_option linter.unusedVariables false in
example (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
    (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6137 : BitVec 64) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (g gB gL : Int → Int)
    (hroom : 12 ≤ (Lc : Int)) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 10 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen (BitVec.ofNat 64 12) s_w6137 0 s_name_addr s_p s_48 s_65 (put call ([] ++ List.replicate 12 0) g) gB gL := by
  unfold TWV; refine goWj 10 rfl rfl rfl ?_; vrunVW FatWj_subst
  trace_state
  sorry

end Brownfield.WJP4
