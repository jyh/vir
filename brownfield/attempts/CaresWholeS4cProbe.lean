/- STATUS-vir row 792 S4c PROBE 15 (never a proof): the composite's SKELETON for max_udp_size = 0. The chain w0W → l1W → w4 →
  hdr6W → hdrW → dotW → o19W → (Hok) endW → (H52) w52X → 53 / 54 is applied by explicit positional refines; every spec or
  arithmetic side condition and every terminal is `sorry`. It checks only that the interfaces unify. -/
import Brownfield.GreenCaresWholeJS3c2b
import Brownfield.GreenCaresWholeJS3c2c
import Brownfield.GreenCaresWholeJS3c2d
import Brownfield.GreenCaresWholeJS4a
import Brownfield.GreenCaresWholeJV2
import Brownfield.CaresWholeSpec

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR byt)

/-- The header query writes (bytes 0–11). -/
def hdrB15 (qid rd udp : Nat) : List Nat :=
  CWS.be16 qid ++ [if rd = 0 then 0 else 1, 0] ++ CWS.be16 1 ++ CWS.be16 0 ++ CWS.be16 0 ++ CWS.be16 (if udp = 0 then 0 else 1)

/-- The heap at the return: query's buffer, or (the name failed to encode) the header and what the writer wrote. -/
def heapW15 (s : List Nat) (qid rd ty cl udp : Nat) : List Nat :=
  if (CS.enc s).2 = true then CWS.qbytes s qid rd ty cl udp else hdrB15 qid rd udp ++ (CS.enc s).1

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int)

theorem queryW_p15 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int)
    (z : Int) (hz : 0 ≤ z) (hzL : z < (Ln : Int)) (hz31 : z < 2147483648) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (hu : s_max_udp_size = 0#32) (hLc : (Lc : Int) = z + 18) :
    TWV name call bufp buflenp Ln Lc fn
      (.const (.bits .w32 (BitVec.ofInt 32 (CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).1)))
      (put call (heapW15 (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat) gC)
      (Function.update gB (bufp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int))
      (Function.update gL (buflenp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.1 : Int))
      0 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  -- block 0: the entry
  refine w0W name call bufp buflenp Ln Lc fn _ _ _ _ s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL ?_
  -- blocks 1–3: strlen from c = 0
  refine l1W name call bufp buflenp Ln Lc fn _ _ _ _ s_dnsclass s_type s_id s_rd s_max_udp_size (BitVec.ofNat 32 0) s_dnsclass s_type s_id s_rd s_max_udp_size (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) 0 0 s_48 s_65 gC _ _ z hzL sorry hz0 hnz hbyte ?_ _ _ 0 rfl (le_refl 0) hz (by decide)
  -- block 4: the allocation's size (len is dead after it)
  refine w4 name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu ?_
  intro n_len
  -- blocks 6–9: memset 12; blocks 10–14: the header
  refine hdr6W name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) ?_
  refine hdrW name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) ?_
  intro b0 b1 b2 b11 hb0 hb1 hb2 hb11
  -- blocks 15–18: the "." name
  refine dotW name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) hbyte sorry ?_
  intro m hm
  -- blocks 19–45: the labels
  refine o19W name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ([b0, b1, b2, 0, 0, 1, 0, 0, 0, 0, 0, b11] ++ (CS.encW (bsR name fn z m)).1) (CS.encW (bsR name fn z m)).2 _ z hzL hz0 hnz
    sorry sorry hbyte ?_ ?_ _ _ _ _ _ _ _ _ rfl (by omega) sorry sorry sorry rfl rfl rfl
  · -- Hfail: the name does not encode
    intro P ln t m' p b15 b31 hOut hOk
    trace_state
    sorry
  · -- Hok: block 46
    intro P rv ln t m' p b15 b31 hOut hOk hPt
    refine endW name call bufp buflenp Ln Lc fn _ _ _ _ P gC t hPt (by omega) sorry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    · intro q' c0 c1 c2 c3 hq' hc0 hc1 hc2 hc3 hu'
      exact absurd hu hu'
    · intro q' c0 c1 c2 c3 hq' hc0 hc1 hc2 hc3 hu'
      refine w52X name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q' _ _ _ hu' (by omega) sorry ?_ ?_
      · intro h271
        trace_state
        sorry
      · intro h271
        refine w54X name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
        trace_state
        sorry

end

end Brownfield.WJ
