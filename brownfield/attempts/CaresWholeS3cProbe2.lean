/-
  STATUS-vir row 792 S3c-1 PROBE 2 (a design probe, never a proof: every goal ends in `sorry`): where `vrunVW` stops in
  block 1 (strlen) after `toIntS` by `mopR`, with the byte facts in context (bf-714: l1W's `ite_cases` found no `ite`).
-/
import Brownfield.GreenCaresWholeJ

namespace Brownfield.WJP2
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst)

set_option linter.unusedVariables false in
example (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
    (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int) (z c : Int)
    (hz63 : z < 2 ^ 63) (hc0 : 0 ≤ c) (hcz : c ≤ z) (hcL : c < (Ln : Int))
    (hbc : 0 ≤ fn (name + c) ∧ fn (name + c) ≤ 255) (hbc' : 0 ≤ fn (name + (0 + c)) ∧ fn (name + (0 + c)) ≤ 255) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 1 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr (BitVec.ofInt 64 c) s_buflen s_w6 s_w6137 s_q 0 s_p s_48 s_65 gC gB gL := by
  unfold TWV; refine goWj 1 rfl rfl rfl ?_; vnorm FatWj_subst
  refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 c))]) (c := .int c) rfl
    (by rw [constsOf_one, Option.bind_some]
        exact toIntS64 (by omega) (by have h63 : z < 9223372036854775808 := hz63; omega)) ?_
  vrunVW FatWj_subst
  trace_state
  sorry

end Brownfield.WJP2
