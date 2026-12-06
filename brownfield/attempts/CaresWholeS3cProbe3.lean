/- STATUS-vir row 792 S3c-1 PROBE 3 (never a proof): l1W cut after its first vrunVW (bf-714 :66). -/
import Brownfield.GreenCaresV1
import Brownfield.GreenCaresWholeJ

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ not_dec_true)
open Brownfield.SU (put put_nil put_snoc dec_false)

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
theorem l1W_probe3 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int) (z : Int) (hzL : z < (Ln : Int)) (hz63 : z < 2 ^ 63)
    (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (H4 : TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 4 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr (BitVec.ofInt 64 (z)) s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL) :
    ∀ (k : Nat) (n : BitVec 64) (c : Int), k = (z - c).toNat → 0 ≤ c → c ≤ z → n = BitVec.ofInt 64 c →
      TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 1 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr n s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n c hk hc0 hcz hn
    subst hn
    have hcL : c < (Ln : Int) := by omega
    unfold TWV; refine goWj 1 rfl rfl rfl ?_; vnorm FatWj_subst
    -- `toIntS len`: c is in the i64 range (z < 2^63)
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 c))]) (c := .int c) rfl
      (by rw [constsOf_one, Option.bind_some]
          exact toIntS64 (by omega) (by have h63 : z < 9223372036854775808 := hz63; omega)) ?_
    -- the poison join after the load: name[c] is a byte (hbyte), in both forms of the cell's address
    have hbc : 0 ≤ fn (name + c) ∧ fn (name + c) ≤ 255 := hbyte c hc0 hcL
    have hbc' : 0 ≤ fn (name + (0 + c)) ∧ fn (name + (0 + c)) ≤ 255 := by simpa only [Int.zero_add] using hbc
    vrunVW FatWj_subst
    trace_state
    sorry

end

end Brownfield.WJ
