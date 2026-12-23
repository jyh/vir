/-
  STATUS-vir row 801 stage S3c-2b FORM PROBE (hand-written; NOT of record, nothing proved): why the deciding stepper did not
  decide block 46's first movechk guard (`q + 1 = 0`, false when 0 ≤ q) in probe bf-820. g1 shows the goal at the block's head;
  g2 applies `srcR_ite_false` with hinr by hand and shows the Bool goal the deciding simp must close; g3 runs that simp and shows
  what it leaves for vomega.
-/
import Brownfield.S2B.SrcWj3

namespace Brownfield.SRCWJ.G46
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRCWJ

section
variable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int)

theorem g1 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (h0 : 0 ≤ s_q) :
    SRW R name call bufp buflenp 46 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 := by
  intro σ hσ
  refine goRW 46 rfl rfl rfl ?_; (try vnorm WJ.FatWj_subst)
  trace_state
  sorry

theorem g2 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (h0 : 0 ≤ s_q) :
    SRW R name call bufp buflenp 46 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 := by
  intro σ hσ
  refine goRW 46 rfl rfl rfl ?_; (try vnorm WJ.FatWj_subst)
  refine srcR_ite_false rfl ?_ (by hinr [Atom.InR₂]) ?_
  · trace_state
    sorry
  · sorry

theorem g3 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (h0 : 0 ≤ s_q) :
    SRW R name call bufp buflenp 46 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 := by
  intro σ hσ
  refine goRW 46 rfl rfl rfl ?_; (try vnorm WJ.FatWj_subst)
  refine srcR_ite_false rfl ?_ (by hinr [Atom.InR₂]) ?_
  · simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule]
    trace_state
    sorry
  · sorry

end

end Brownfield.SRCWJ.G46
