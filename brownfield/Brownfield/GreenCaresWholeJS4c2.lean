/-
  STATUS-vir row 792 S4c-2 (PREDICTIONS-CARES-WHOLE-S4C-2; HAND-WRITTEN): the WHOLE of c-ares ares_create_query 1.12.0 over its
  hardened term, against `CWS.query`, when max_udp_size ≠ 0 (queryW1), then for every max_udp_size (queryW), and two closed
  WITNESSES that the hypotheses hold of a concrete name and region. queryW1 is queryW0's chain (S4c-1, green at bf-762) with
  w4n for w4, endW's H47 live (its H52 absurd), and the OPT record between: opt47W → optW → w52nX → 53 / w54X → 55.
-/
import Brownfield.GreenCaresWholeJS4c1

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR bsN byt)

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int)

/-- The WHOLE of ares_create_query 1.12.0 (hardened term, max_udp_size ≠ 0) against `CWS.query`: as queryW0, with the
  region of the C's size z + 2 + 12 + 4 + 11 and the OPT record in the buffer. -/
theorem queryW1 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int)
    (z : Int) (hz : 0 ≤ z) (hzL : z < (Ln : Int)) (hz31 : z < 2147483648) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (hu : s_max_udp_size ≠ 0#32) (hLc : (Lc : Int) = z + 29) :
    TWV name call bufp buflenp Ln Lc fn
      (.const (.bits .w32 (BitVec.ofInt 32 (CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).1)))
      (put call (heapW (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat) gC)
      (Function.update gB (bufp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int))
      (Function.update gL (buflenp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.1 : Int))
      0 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  have hu0 : s_max_udp_size.toNat ≠ 0 := fun h => hu ((bv0 _).mp h)
  -- block 0: the entry
  refine w0W name call bufp buflenp Ln Lc fn _ _ _ _ s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL ?_
  -- blocks 1–3: strlen from c = 0
  refine l1W name call bufp buflenp Ln Lc fn _ _ _ _ s_dnsclass s_type s_id s_rd s_max_udp_size (BitVec.ofNat 32 0) s_dnsclass s_type s_id s_rd s_max_udp_size (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) 0 0 s_48 s_65 gC _ _ z hzL (by omega) hz0 hnz hbyte ?_ _ _ 0 rfl (le_refl 0) hz (by decide)
  -- block 4: the allocation's size, + 11 (len is dead after it)
  refine w4n name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu ?_
  intro n_len
  -- blocks 6–9: memset 12; blocks 10–14: the header
  refine hdr6W name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) ?_
  refine hdrW name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) ?_
  intro b0 b1 b2 b11 hb0 hb1 hb2 hb11
  -- blocks 15–18: the "." name
  have hLn : byt name fn 0 = 46 → 1 < (Ln : Int) := by
    intro h46
    have hpos : 0 < z := by
      rcases Int.lt_or_eq_of_le hz with h | h
      · exact h
      · exfalso
        subst h
        have : byt name fn 0 = 0 := by unfold byt; rw [hz0]; rfl
        omega
    omega
  refine dotW name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) hbyte hLn ?_
  intro m hm
  obtain ⟨hE, hm0, hmz⟩ := enc_dot name fn z m hz hz0 hnz hm
  -- blocks 19–45: the labels
  refine o19W name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ([b0, b1, b2, 0, 0, 1, 0, 0, 0, 0, 0, b11] ++ (CS.encW (bsR name fn z m)).1) (CS.encW (bsR name fn z m)).2 _ z hzL hz0 hnz
    (by omega) (by omega) hbyte ?_ ?_ _ _ _ _ _ _ _ _ rfl (by omega) hm0 (by omega) hmz rfl rfl rfl
  · -- Hfail: the name does not encode
    intro P ln t m' p b15 b31 hOut hOk
    have hf : (CS.enc (bsR name fn z 0)).2 = false := by rw [hE]; exact hOk
    have hQ := query_fail (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat hf
    refine w55E name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [hQ] <;> rfl
    · rw [heapW, hf, if_neg Bool.false_ne_true, hE, hdrB_eq, ← hOut, hb0, hb1, hb2, hb11]
    · rw [hQ] <;> rfl
    · rw [hQ] <;> rfl
  · -- Hok: block 46
    intro P rv ln t m' p b15 b31 hOut hOk hPt
    have hok : (CS.enc (bsR name fn z 0)).2 = true := by rw [hE]; exact hOk
    have hEl : (CS.encW (bsR name fn z m)).1.length ≤ (z - m).toNat + 2 := by
      have := encW_len (bsR name fn z m)
      rwa [bsR_len] at this
    have hPl : P.length + 1 = 12 + (CS.encW (bsR name fn z m)).1.length := by
      have := congrArg List.length hOut
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    refine endW name call bufp buflenp Ln Lc fn _ _ _ _ P gC t hPt (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    · -- 47: max_udp_size ≠ 0, the OPT record
      intro q' c0 c1 c2 c3 hq' hc0 hc1 hc2 hc3 hu'
      have hP2 : ((P ++ [0, c0, c1, c2, c3]).length : Int) = q' := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      -- blocks 47–50: memset 11
      refine opt47W name call bufp buflenp Ln Lc fn _ _ _ _ (P ++ [0, c0, c1, c2, c3]) gC q' hP2 (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      -- block 51: the OPT record
      refine optW name call bufp buflenp Ln Lc fn _ _ _ _ (P ++ [0, c0, c1, c2, c3]) gC q' hP2 (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      intro q'' d0 d1 hq'' hd0 hd1
      -- the buffer at block 52 is query's
      have hL52 : P ++ [0, c0, c1, c2, c3] ++ [0, 0, 41, d0, d1, 0, 0, 0, 0, 0, 0]
          = CWS.qbytes (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat := by
        rw [qbytes_eq, hdrB_eq, hE, ← hb0, ← hb1, ← hb2, ← hb11, hOut, if_neg hu0, hc0, hc1, hc2, hc3, hd0, hd1]
        simp [CWS.be16]
      have hq''len : q'' = ((CWS.qbytes (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).length : Int) := by
        rw [← hL52]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      refine w52nX name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q'' _ _ _ hu' (by omega) (by omega) ?_ ?_
      · -- 53: the buffer is too long
        intro h282
        have hQ := query_long (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat
          (by rw [if_neg hu0]; omega)
        refine w53E name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        · rw [hQ] <;> rfl
        · rw [heapW, if_pos hok, ← hL52]
        · rw [hQ] <;> rfl
        · rw [hQ] <;> rfl
      · -- 54: the buffer, both cells and retval 0
        intro h282
        have hQ := query_ok (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat hok
          (by rw [if_neg hu0]; omega)
        refine w54X name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
        have hbl : (((BitVec.setWidth 32 (BitVec.ofInt 64 (q'' - 0))).toNat : Nat) : Int) = q'' :=
          bl32 q'' (by omega) (by omega)
        refine w55E name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        · rw [hQ] <;> rfl
        · rw [heapW, if_pos hok, ← hL52]
        · rw [hQ, Function.update_idem] <;> rfl
        · rw [hQ, Function.update_idem, hbl, hq''len] <;> rfl
    · intro q' c0 c1 c2 c3 hq' hc0 hc1 hc2 hc3 hu'
      exact absurd hu' hu

/-- **The WHOLE of c-ares ares_create_query 1.12.0** (the W twin's hardened term, T's term for it) against `CWS.query`, for
  every max_udp_size: the heap region is the C's own allocation, strlen + 2 + 12 + 4, + 11 when max_udp_size ≠ 0. -/
theorem queryW (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int)
    (z : Int) (hz : 0 ≤ z) (hzL : z < (Ln : Int)) (hz31 : z < 2147483648) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (hLc : (Lc : Int) = z + 18 + (if s_max_udp_size = 0#32 then 0 else 11)) :
    TWV name call bufp buflenp Ln Lc fn
      (.const (.bits .w32 (BitVec.ofInt 32 (CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).1)))
      (put call (heapW (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat) gC)
      (Function.update gB (bufp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int))
      (Function.update gL (buflenp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.1 : Int))
      0 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  by_cases hu : s_max_udp_size = 0#32
  · rw [if_pos hu] at hLc
    exact queryW0 name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z hz hzL hz31 hz0 hnz hbyte hu (by omega)
  · rw [if_neg hu] at hLc
    exact queryW1 name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z hz hzL hz31 hz0 hnz hbyte hu (by omega)

end

/-! ### Witnesses: the hypotheses hold of a concrete name ("a", its NUL at 1) and the C's own region -/

/-- max_udp_size = 0: the region is 19 bytes. -/
example (call bufp buflenp : Int) (s_dnsclass s_type : BitVec 32) (s_id : BitVec 16) (s_rd s_retval s_dnsclass_addr s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr s_max_udp_size_addr : BitVec 32) (s_len s_buflen s_w6 s_w6137 : BitVec 64) (s_q s_name_addr s_p : Int) (s_48 s_65 : Bool) (gC gB gL : Int → Int) :=
  queryW 0 call bufp buflenp 2 19 (fun a => if a = 0 then 97 else 0) s_dnsclass s_type s_id s_rd 0#32 s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL
    1 (by decide) (by decide) (by decide) (by decide)
    (fun j h0 h1 => by obtain rfl : j = 0 := (by omega); decide)
    (fun j h0 h1 => by by_cases hj : (0 : Int) + j = 0 <;> simp [hj])
    (by decide)

/-- max_udp_size = 1280: the region is 30 bytes. -/
example (call bufp buflenp : Int) (s_dnsclass s_type : BitVec 32) (s_id : BitVec 16) (s_rd s_retval s_dnsclass_addr s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr s_max_udp_size_addr : BitVec 32) (s_len s_buflen s_w6 s_w6137 : BitVec 64) (s_q s_name_addr s_p : Int) (s_48 s_65 : Bool) (gC gB gL : Int → Int) :=
  queryW 0 call bufp buflenp 2 30 (fun a => if a = 0 then 97 else 0) s_dnsclass s_type s_id s_rd 1280#32 s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL
    1 (by decide) (by decide) (by decide) (by decide)
    (fun j h0 h1 => by obtain rfl : j = 0 := (by omega); decide)
    (fun j h0 h1 => by by_cases hj : (0 : Int) + j = 0 <;> simp [hj])
    (by decide)

end Brownfield.WJ

#print axioms Brownfield.WJ.queryW1
#print axioms Brownfield.WJ.queryW
