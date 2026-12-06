/-
  STATUS-vir row 792 S4c-1 (PREDICTIONS-CARES-WHOLE-S4C-1; HAND-WRITTEN): the WHOLE of c-ares ares_create_query 1.12.0 over its
  hardened term, against `CWS.query`, when max_udp_size = 0. The chain is skeleton probe 15's (bf-760), whose positional
  argument counts unified at its first build: w0W → l1W → w4 → hdr6W → hdrW → dotW → o19W, then Hfail → 55, or Hok → endW
  → w52X → 53 (too long) or w54X → 55. The post parameters are fixed at the top from `query`: the return code, the heap
  (query's buffer, or the header and the writer's partial output when the name does not encode) and both cells. Each
  terminal closes by w53E/w55E, whose four equations are the spec work. The spec-side tools are lemma probe 14's (bf-759).
-/
import Brownfield.GreenCaresWholeJS3c2b
import Brownfield.GreenCaresWholeJS3c2c
import Brownfield.GreenCaresWholeJS3c2d
import Brownfield.GreenCaresWholeJS4a
import Brownfield.GreenCaresWholeJV2
import Brownfield.CaresWholeSpec
import Brownfield.GreenCaresRelA1
import Brownfield.GreenUnescM2V2

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR bsN byt)

/-! ### The spec-side tools (lemma probe 14, bf-759) -/

theorem lc_le : ∀ (n : Nat) (s : List Nat), s.length ≤ n → CK.lc s ≤ s.length
  | _, [], _ => by simp [CK.lc]
  | _, [_], _ => by simp [CK.lc]
  | 0, _ :: _ :: _, hn => by simp at hn
  | n + 1, b :: c :: r, hn => by
    simp only [List.length_cons] at hn
    by_cases h : b = 92
    · have ih := lc_le n r (by omega)
      have e : CK.lc (b :: c :: r) = 1 + CK.lc r := by simp [CK.lc, h]
      rw [e]
      simp only [List.length_cons]
      omega
    · have ih := lc_le n (c :: r) (by simp only [List.length_cons]; omega)
      have e : CK.lc (b :: c :: r) = 1 + CK.lc (c :: r) := by simp [CK.lc, h]
      rw [e]
      simp only [List.length_cons] at ih ⊢
      omega

/-- The writer's bytes are at most the name's bytes plus 2: the room every block asks. -/
theorem encW_len (s : List Nat) : (CS.encW s).1.length ≤ s.length + 2 := by
  have h1 := CRA1.relA1_main s.length s (Nat.le_refl _)
  have h2 := lc_le s.length s (Nat.le_refl _)
  have h3 : CRA1.tlA s ≤ 1 := by unfold CRA1.tlA; split <;> omega
  unfold CRA1.cntA1L at h1
  omega

theorem bsR_len (name : Int) (fn : Int → Int) (z m : Int) : (bsR name fn z m).length = (z - m).toNat :=
  SM.bsN_len name fn _ m

/-- dotW's disjunction (m = 1 exactly for the name ".") makes `enc` of the whole name the writer's `encW` from m. -/
theorem enc_dot (name : Int) (fn : Int → Int) (z m : Int) (hz : 0 ≤ z) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z)
    (hm : (m = 1 ∧ byt name fn 0 = 46 ∧ BitVec.ofInt 8 (fn (name + 1)) = 0) ∨
      (m = 0 ∧ ¬ (byt name fn 0 = 46 ∧ BitVec.ofInt 8 (fn (name + 1)) = 0))) :
    CS.enc (bsR name fn z 0) = CS.encW (bsR name fn z m) ∧ 0 ≤ m ∧ m ≤ z := by
  rcases hm with ⟨rfl, h46, h1⟩ | ⟨rfl, hn⟩
  · have hz1 : z = 1 := by
      have hpos : 0 < z := by
        rcases Int.lt_or_eq_of_le hz with h | h
        · exact h
        · exfalso
          subst h
          have : byt name fn 0 = 0 := by unfold byt; rw [hz0]; rfl
          omega
      by_contra hne
      exact hnz 1 (by omega) (by omega) h1
    subst hz1
    have hs : bsR name fn 1 0 = [46] := by
      simp [bsR, bsN, h46]
    have he : bsR name fn 1 1 = [] := by simp [bsR, bsN]
    refine ⟨?_, by omega, by omega⟩
    rw [hs, he]
    simp [CS.enc]
  · refine ⟨?_, le_refl 0, hz⟩
    unfold CS.enc
    rw [if_neg]
    intro hs
    have hl := congrArg List.length hs
    rw [bsR_len] at hl
    simp only [List.length_cons, List.length_nil] at hl
    have hz1 : z = 1 := by omega
    subst hz1
    apply hn
    refine ⟨?_, hz0⟩
    have h0 : bsR name fn 1 0 = [byt name fn 0] := by simp [bsR, bsN]
    rw [h0] at hs
    simpa using hs

/-- A field is zero as a natural exactly when it is zero as a bit vector. -/
theorem bv0 {n : Nat} (x : BitVec n) : x.toNat = 0 ↔ x = 0#n := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [h]
  · intro h
    subst h
    simp

/-! ### The spec's buffer -/

/-- The header query writes (bytes 0–11). -/
def hdrB (qid rd udp : Nat) : List Nat :=
  CWS.be16 qid ++ [if rd = 0 then 0 else 1, 0] ++ CWS.be16 1 ++ CWS.be16 0 ++ CWS.be16 0 ++ CWS.be16 (if udp = 0 then 0 else 1)

/-- The heap at the return: query's buffer, or (the name does not encode) the header and what the writer wrote. -/
def heapW (s : List Nat) (qid rd ty cl udp : Nat) : List Nat :=
  if (CS.enc s).2 = true then CWS.qbytes s qid rd ty cl udp else hdrB qid rd udp ++ (CS.enc s).1

theorem qbytes_eq (s : List Nat) (qid rd ty cl udp : Nat) :
    CWS.qbytes s qid rd ty cl udp = hdrB qid rd udp ++ (CS.enc s).1 ++ CWS.be16 ty ++ CWS.be16 cl
      ++ (if udp = 0 then [] else [0] ++ CWS.be16 41 ++ CWS.be16 udp ++ [0, 0, 0, 0, 0, 0]) := rfl

/-- The header in hdrW's form: the RD bit and ARCOUNT read from the bit vectors. -/
theorem hdrB_eq (s_id : BitVec 16) (s_rd s_u : BitVec 32) :
    hdrB s_id.toNat s_rd.toNat s_u.toNat = [s_id.toNat / 256 % 256, s_id.toNat % 256, if s_rd = 0#32 then 0 else 1, 0, 0, 1,
      0, 0, 0, 0, 0, if s_u = 0#32 then 0 else 1] := by
  by_cases h1 : s_u = 0#32 <;> by_cases h2 : s_rd = 0#32 <;> simp [hdrB, CWS.be16, h1, h2, bv0]

theorem query_fail (s : List Nat) (qid rd ty cl udp : Nat) (h : (CS.enc s).2 = false) :
    CWS.query s qid rd ty cl udp = (8, 0, 0, []) := by
  simp [CWS.query, h]

theorem query_long (s : List Nat) (qid rd ty cl udp : Nat)
    (h : ¬ (CWS.qbytes s qid rd ty cl udp).length ≤ 255 + 12 + 4 + (if udp = 0 then 0 else 11)) :
    CWS.query s qid rd ty cl udp = (8, 0, 0, []) := by
  unfold CWS.query
  rw [if_neg (fun hc => h hc.2)]

theorem query_ok (s : List Nat) (qid rd ty cl udp : Nat) (h1 : (CS.enc s).2 = true)
    (h2 : (CWS.qbytes s qid rd ty cl udp).length ≤ 255 + 12 + 4 + (if udp = 0 then 0 else 11)) :
    CWS.query s qid rd ty cl udp
      = (0, (CWS.qbytes s qid rd ty cl udp).length, 1, CWS.qbytes s qid rd ty cl udp) := by
  unfold CWS.query
  rw [if_pos ⟨h1, h2⟩]

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int)

/-! ### The two exits, their post given by equations -/

theorem w55E (v0 : Atom₂) (hC hB hL gC gB gL : Int → Int) (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool)
    (hv : v0 = .const (.bits .w32 s_retval)) (hc : hC = gC) (hb : hB = gB) (hl : hL = gL) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 55 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  subst hv hc hb hl
  exact w55 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem w53E (v0 : Atom₂) (hC hB hL gC gB gL : Int → Int) (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool)
    (hv : v0 = .const (.bits .w32 8#32)) (hc : hC = gC) (hb : hB = gB) (hl : hL = gL) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 53 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  subst hv hc hb hl
  exact w53 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### The whole, max_udp_size = 0 -/

/-- The WHOLE of ares_create_query 1.12.0 (hardened term, max_udp_size = 0) against `CWS.query`: from the entry with any
  state, a name whose NUL is at z (z < 2^31, every byte before it non-zero) and a heap region of exactly the C's size
  z + 2 + 12 + 4, the return value is query's code, *bufp its tag, *buflenp its length, and the heap its buffer. -/
theorem queryW0 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_q : Int) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gC gB gL : Int → Int)
    (z : Int) (hz : 0 ≤ z) (hzL : z < (Ln : Int)) (hz31 : z < 2147483648) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (hu : s_max_udp_size = 0#32) (hLc : (Lc : Int) = z + 18) :
    TWV name call bufp buflenp Ln Lc fn
      (.const (.bits .w32 (BitVec.ofInt 32 (CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).1)))
      (put call (heapW (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat) gC)
      (Function.update gB (bufp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int))
      (Function.update gL (buflenp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.1 : Int))
      0 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL := by
  have hu0 : s_max_udp_size.toNat = 0 := (bv0 _).mpr hu
  -- block 0: the entry
  refine w0W name call bufp buflenp Ln Lc fn _ _ _ _ s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 s_q s_name_addr s_p s_48 s_65 gC gB gL ?_
  -- blocks 1–3: strlen from c = 0
  refine l1W name call bufp buflenp Ln Lc fn _ _ _ _ s_dnsclass s_type s_id s_rd s_max_udp_size (BitVec.ofNat 32 0) s_dnsclass s_type s_id s_rd s_max_udp_size (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) 0 0 s_48 s_65 gC _ _ z hzL (by omega) hz0 hnz hbyte ?_ _ _ 0 rfl (le_refl 0) hz (by decide)
  -- block 4: the allocation's size (len is dead after it)
  refine w4 name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu ?_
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
    · intro q' c0 c1 c2 c3 hq' hc0 hc1 hc2 hc3 hu'
      exact absurd hu hu'
    · intro q' c0 c1 c2 c3 hq' hc0 hc1 hc2 hc3 hu'
      -- the buffer at block 52 is query's
      have hL52 : P ++ [0, c0, c1, c2, c3]
          = CWS.qbytes (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat := by
        rw [qbytes_eq, hdrB_eq, hE, ← hb0, ← hb1, ← hb2, ← hb11, hOut, hu0, if_pos rfl, hc0, hc1, hc2, hc3]
        simp [CWS.be16]
      have hq'len : q' = ((CWS.qbytes (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).length : Int) := by
        rw [← hL52]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      refine w52X name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q' _ _ _ hu' (by omega) (by omega) ?_ ?_
      · -- 53: the buffer is too long
        intro h271
        have hQ := query_long (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat
          (by rw [hu0, if_pos rfl]; omega)
        refine w53E name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        · rw [hQ] <;> rfl
        · rw [heapW, if_pos hok, ← hL52]
        · rw [hQ] <;> rfl
        · rw [hQ] <;> rfl
      · -- 54: the buffer, both cells and retval 0
        intro h271
        have hQ := query_ok (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat hok
          (by rw [hu0, if_pos rfl]; omega)
        refine w54X name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
        have hbl : (((BitVec.setWidth 32 (BitVec.ofInt 64 (q' - 0))).toNat : Nat) : Int) = q' :=
          bl32 q' (by omega) (by omega)
        refine w55E name call bufp buflenp Ln Lc fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
        · rw [hQ] <;> rfl
        · rw [heapW, if_pos hok, ← hL52]
        · rw [hQ, Function.update_idem] <;> rfl
        · rw [hQ, Function.update_idem, hbl, hq'len] <;> rfl

end

end Brownfield.WJ

#print axioms Brownfield.WJ.lc_le
#print axioms Brownfield.WJ.encW_len
#print axioms Brownfield.WJ.bsR_len
#print axioms Brownfield.WJ.enc_dot
#print axioms Brownfield.WJ.bv0
#print axioms Brownfield.WJ.qbytes_eq
#print axioms Brownfield.WJ.hdrB_eq
#print axioms Brownfield.WJ.query_fail
#print axioms Brownfield.WJ.query_long
#print axioms Brownfield.WJ.query_ok
#print axioms Brownfield.WJ.w55E
#print axioms Brownfield.WJ.w53E
#print axioms Brownfield.WJ.queryW0
