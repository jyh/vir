/-
  STATUS-vir row 860 P5c, part 2 of 2 (PREDICTIONS-MUSL-ITEM5-P5C): musl v1.1.1's VALUE, TOTAL, on its OWN hypotheses. From the
  closed term's entry (one `ofInt 32 space`), through blocks 0-5 (the clamp `if (space > 256) space = 256;`, `p == end`, `!*p`),
  into the walk from block 6 (`for (;;)`), by induction on `DNS.walk1`'s FUEL (Brownfield/DnSpec1.lean): `walk6`. v1.1.1 has no
  counter, so the measure is the spec's: the hypothesis that walk1 ENDS within n iterations (`dnSpec1 … n = some r`) carries
  the induction, and `TripleH` (Brownfield/TripleH.lean) makes the statement say the run RETURNS. The second hypothesis is
  v1.1.1's own COPY clause, `dnFitsS1`: every label it copies keeps |out| + b + 1 ≤ space (dest's own cells). Neither is
  v1.1.2's domain; P5d meets them there (P5b's `dnSpec1_dom_unique`, and room monotonicity of `fits1`).
  `eDn1_eq`'s right-hand side is tools/splice_entry_cv.py's output, spliced by tools/mk_dn1_c.py (never typed; `--check`).
  Closed witnesses at D2 (census T6) and D4 (census P092), each hypothesis decided by the kernel.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDn1H
import Brownfield.DnSpec1

namespace Brownfield.DNV.One
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH mopRH)

/-- v1.1.1's own COPY clause at fuel n: along walk1's branches, every label it copies keeps |out| + b + 1 ≤ space, dest's own
  cells (no clamp on the room; v1.1.1's test is against space clamped to 256, which never shrinks). -/
def dnFitsS1 (msg : List Int) (en src space : Int) (n : Nat) : Bool :=
  if src = en ∨ msg.getD src.toNat 0 = 0 then true
  else DNS.fits1 msg en (if space > 256 then 256 else space) space n src []

/-! ## The walk: block 6 onward, by induction on walk1's fuel -/

/-- THE WALK. At block 6 with the read offset p, dest holding `out` from its base (dest.addr = |out|), space.addr = cap (the
  clamped space), len = ln (−1 while unset): if walk1 ENDS within n iterations from (p, out, ln) with value o, and every label
  it copies within them fits `room` (`fits1`), with room ≤ dest's length, the term RETURNS in PostDn for o. Under `Bytes`,
  en ≤ Lb, MsgLen, 0 ≤ src and 0 ≤ cap ≤ 256. CPS-free (every exit reaches block 27). -/
theorem walk6 {base dest : Int} {Lb Ld : Nat} {fb gd : Int → Int} {o : Int × List Int} {s_space : BitVec 32}
    {s_end s_src en src cap room : Int}
    (hbyte : Bytes base Lb fb) (hLb : en ≤ (Lb : Int)) (hmsg : en ≤ 65535) (hsrc : 0 ≤ src)
    (hc0 : 0 ≤ cap) (hc1 : cap ≤ 256) (hroom : room ≤ (Ld : Int)) :
    ∀ (n : Nat) (p ln : Int) (out : List Int) (R J : BitVec 32) (g : Int → Int),
      0 ≤ p → p < en → -1 ≤ ln → ln ≤ en + 1 → (ln < 0 → src ≤ p) → g = dnPut dest out gd →
      DNS.walk1 (msgOf base fb en) en src cap n p out ln = some o →
      DNS.fits1 (msgOf base fb en) en cap room n p out = true →
      TDn1H base dest Lb Ld fb gd o 6 s_space R (BitVec.ofInt 32 cap) (BitVec.ofInt 32 ln) J en src p
        (out.length : Int) s_end s_src g := by
  intro n
  induction n with
  | zero =>
    intro p ln out R J g _ _ _ _ _ _ hw _
    simp [DNS.walk1] at hw
  | succ n ih =>
    intro p ln out R J g hp0 hpe hl0 hl1 hls hg hw hf
    have hb := hbyte p hp0 (by omega)
    simp only [DNS.walk1] at hw
    simp only [DNS.fits1] at hf
    rw [msgOf_getD base fb en p hp0 hpe] at hw
    rw [msgOf_getD base fb en p hp0 hpe] at hf
    refine u6 hp0 (by omega) hb (fun hhi => ?_) (fun hhi => ?_)
    · -- a pointer
      rw [if_pos hhi] at hw
      rw [if_pos hhi] at hf
      refine u7 (fun he => ?_) (fun he => ?_)
      · rw [if_pos he] at hw
        exact u8 (someEq hw) hg
      · rw [if_neg he] at hw
        rw [if_neg he] at hf
        have hb1 := hbyte (p + 1) (by omega) (by omega)
        rw [msgOf_getD base fb en (p + 1) (by omega) (by omega),
          show ((((fb (base + p)).toNat &&& 0x3F) <<< 8 ||| (fb (base + (p + 1))).toNat : Nat) : Int)
            = jOf (fb (base + p)) (fb (base + (p + 1))) from rfl] at hw
        rw [msgOf_getD base fb en (p + 1) (by omega) (by omega),
          show ((((fb (base + p)).toNat &&& 0x3F) <<< 8 ||| (fb (base + (p + 1))).toNat : Nat) : Int)
            = jOf (fb (base + p)) (fb (base + (p + 1))) from rfl] at hf
        have hj := jOf_lt (fb (base + p)) (fb (base + (p + 1))) hb1.1 hb1.2
        refine u9 (by omega) (by omega) hp0 (by omega) hb hb1 (fun hneg J' hJ' => ?_) (fun hneg J' hJ' => ?_)
        · subst hJ'
          rw [if_pos hneg] at hw
          refine u10 (fun L' hL' => ?_)
          subst hL'
          refine u11 hj.1 (by omega) (by omega) (by omega) (fun hge => ?_) (fun hge => ?_)
          · rw [if_pos (show jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            exact u12 (someEq hw) hg
          · rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hf
            refine u13 hj.1 (by omega) (by omega) (fun p' hp' => ?_)
            subst hp'
            refine u26 ?_
            have hsp := hls hneg
            exact ih _ (p + 2 - src) out R _ g hj.1 (by omega) (by omega) (by omega)
              (fun h => absurd h (by omega)) hg hw hf
        · subst hJ'
          rw [if_neg hneg] at hw
          refine u11 hj.1 (by omega) (by omega) (by omega) (fun hge => ?_) (fun hge => ?_)
          · rw [if_pos (show jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            exact u12 (someEq hw) hg
          · rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hf
            refine u13 hj.1 (by omega) (by omega) (fun p' hp' => ?_)
            subst hp'
            refine u26 ?_
            exact ih _ ln out R _ g hj.1 (by omega) hl0 hl1 (fun h => absurd h hneg) hg hw hf
    · -- a label, or the end
      rw [if_neg (fun h => h hhi)] at hw
      rw [if_neg (fun h => h hhi)] at hf
      refine u14 hp0 (by omega) hb (fun hnz => ?_) (fun hz => ?_)
      · -- a label of b = *p bytes
        rw [if_pos (show (fb (base + p)).toNat ≠ 0 by omega)] at hw
        rw [if_pos (show (fb (base + p)).toNat ≠ 0 by omega)] at hf
        refine u15 hp0 (by omega) (by omega) (by omega) (by omega) hb (fun hr => ?_) (fun hr => ?_)
        · rw [if_pos (show ((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
              ((fb (base + p)).toNat : Int) + 1 > cap from Or.inl (by omega))] at hw
          exact u17 (someEq hw) hg
        · refine u16 (by omega) (by omega) (by omega) (by omega) (fun hr' => ?_) (fun hr' => ?_)
          · rw [if_pos (show ((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
                ((fb (base + p)).toNat : Int) + 1 > cap from Or.inr (by omega))] at hw
            exact u17 (someEq hw) hg
          · rw [if_neg (show ¬ (((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
                ((fb (base + p)).toNat : Int) + 1 > cap) by omega)] at hw
            rw [if_neg (show ¬ (((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
                ((fb (base + p)).toNat : Int) + 1 > cap) by omega)] at hf
            rw [Bool.and_eq_true, decide_eq_true_eq] at hf
            refine u18 ?_
            have hP : p + ((fb (base + p)).toNat : Int) + 1 < en := by omega
            refine u19 base dest Lb Ld fb gd o s_space R (BitVec.ofInt 32 cap) (BitVec.ofInt 32 ln) en src
              s_end s_src hbyte (p + ((fb (base + p)).toNat : Int) + 1)
              ((out.length : Int) + ((fb (base + p)).toNat : Int) + 1)
              (out ++ dnCells base p fb (fb (base + p)).toNat ++ [dnTail (fb (base + (p + ((fb (base + p)).toNat : Int) + 1)))])
              (by omega) (hDL := by omega) (fun j p' d' g' hp' hd' hg' => ?_) (fb (base + p)).toNat _ p _ out g
              (by rw [toNat32 (a := fb (base + p) + 1) (by omega) (by omega)]; omega)
              (by rw [toNat32 (a := fb (base + p) + 1) (by omega) (by omega)]; omega)
              rfl rfl rfl hp0 rfl hg
            subst hp' hd'
            have hW : out ++ dnCells base p fb (fb (base + p)).toNat
                ++ [dnTail (fb (base + (p + ((fb (base + p)).toNat : Int) + 1)))]
                = out ++ (List.range (fb (base + p)).toNat).map (fun k => (msgOf base fb en).getD (p.toNat + 1 + k) 0)
                  ++ [if (msgOf base fb en).getD (p + ((fb (base + p)).toNat : Int) + 1).toNat 0 ≠ 0 then 46 else 0] := by
              rw [dnCells_spec base fb en (fb (base + p)).toNat p hp0 (by omega),
                msgOf_getD base fb en (p + ((fb (base + p)).toNat : Int) + 1) (by omega) hP]
              all_goals rfl
            have hlen : ((out ++ (List.range (fb (base + p)).toNat).map (fun k => (msgOf base fb en).getD (p.toNat + 1 + k) 0)
                ++ [if (msgOf base fb en).getD (p + ((fb (base + p)).toNat : Int) + 1).toNat 0 ≠ 0 then 46 else 0]).length : Int)
                = (out.length : Int) + ((fb (base + p)).toNat : Int) + 1 := by
              simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
              omega
            refine u25 (u26 ?_)
            have h6 := ih _ ln _ R j g' (by omega) hP hl0 hl1 (fun h => by have := hls h; omega)
              (by rw [hg', hW]) hw hf.2
            rwa [hlen] at h6
      · -- the zero byte: the name ends
        rw [if_neg (show ¬ ((fb (base + p)).toNat ≠ 0) by omega)] at hw
        refine u22 (by omega) (by omega) (fun hneg => ?_) (fun hneg => ?_)
        · rw [if_pos hneg] at hw
          refine u23 (fun L' hL' => ?_)
          subst hL'
          obtain rfl := someEq hw
          subst hg
          exact u24 (u27 base dest Lb Ld fb gd _ s_space _ _ _ en src p _ s_end s_src)
        · rw [if_neg hneg] at hw
          obtain rfl := someEq hw
          subst hg
          exact u24 (u27 base dest Lb Ld fb gd _ s_space _ _ _ en src p _ s_end s_src)

/-! ## The entry: blocks 2-5 into the walk -/

/-- Block 2 at the clamp k (256, or space when space ≤ 256) to the end: −1 when src = end or src's byte is 0; else the walk
  from block 6 with p = src, out = [], len = −1 and space.addr = k, whose value is the spec's at fuel n. -/
theorem entry2 {base dest : Int} {Lb Ld : Nat} {fb gd : Int → Int} {S R J : BitVec 32} {E Sr en src space k : Int}
    {n : Nat} {r : Int × List Int}
    (hbyte : Bytes base Lb fb) (hLb : en ≤ (Lb : Int)) (hmsg : en ≤ 65535) (hsrc : 0 ≤ src) (hse : src ≤ en)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 256) (hsp : space ≤ (Ld : Int)) (hk : (if space > 256 then 256 else space) = k)
    (hr : DNS.dnSpec1 (msgOf base fb en) en src space n = some r)
    (hf : dnFitsS1 (msgOf base fb en) en src space n = true) :
    TDn1H base dest Lb Ld fb gd r 2 S R (BitVec.ofInt 32 k) (BitVec.ofNat Width.w32.n 4294967295) J en src src 0 E Sr gd := by
  refine u2 (fun he => ?_) (fun he => ?_)
  · rw [DNS.dnSpec1, if_pos (Or.inl he)] at hr
    exact u4 (out := []) (someEq hr) (dnPut_nil dest gd).symm
  · have hb := hbyte src hsrc (by omega)
    refine u3 hsrc (by omega) hb (fun hb0 => ?_) (fun hb0 => ?_)
    · have hns : ¬(src = en ∨ (msgOf base fb en).getD src.toNat 0 = 0) := by
        rw [msgOf_getD base fb en src hsrc (by omega)]
        exact fun h => h.elim he hb0
      rw [DNS.dnSpec1, if_neg hns, hk] at hr
      rw [dnFitsS1, if_neg hns, hk] at hf
      refine u5 ?_
      rw [m1_eq]
      exact walk6 hbyte hLb hmsg hsrc hk0 hk1 hsp n src (-1) [] R J gd hsrc (by omega) (le_refl _) (by omega)
        (fun _ => le_refl src) (dnPut_nil dest gd).symm hr hf
    · rw [DNS.dnSpec1, if_pos (Or.inr (by rw [msgOf_getD base fb en src hsrc (by omega)]; exact hb0))] at hr
      exact u4 (out := []) (someEq hr) (dnPut_nil dest gd).symm

set_option maxRecDepth 200000 in
/-- The closed instance is the dispatcher's fix atom applied to block 0's state after one `ofInt 32 space` (the right-hand side
  is tools/splice_entry_cv.py's output, spliced by tools/mk_dn1_c.py, never typed). -/
theorem eDn1_eq (base dest en src space : Int) : DNR.eD (DNJ.e_v1 en src space) base dest =
    .letOp (.m (.ofInt .w32)) [(.const (.int space))] tunit (.app FatDn1 (.pair (.const (.int 0)) (.pair (.var 0) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap base)) (.pair (.const (.cap dest)) (.pair (.const (.int en)) (.pair (.const (.int src)) (.const (.int 0))))))))))))))))) := rfl

/-! ## THE CLAIM: v1.1.1's value, total, on its own hypotheses -/

/-- ROW 860 P5c's CLAIM. For every base region of bytes holding a message (B1, end ≤ 65,535), every dest region of exactly
  `space` cells (an i32 ≥ 0), and every fuel n at which v1.1.1's spec ENDS with r and within which every label it copies fits
  dest's own cells: musl v1.1.1's closed term RETURNS, with r's value, leaving dest holding r's cells over its old contents and
  base unchanged (`TripleH`: no fault, every return meets the post, and some return exists). -/
def DnClaim1H : Prop :=
  ∀ (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int) (n : Nat) (r : Int × List Int),
    B1 Lb en src → SpaceOK Ld space → MsgLen en → Bytes base Lb fb →
    DNS.dnSpec1 (msgOf base fb en) en src space n = some r → dnFitsS1 (msgOf base fb en) en src space n = true →
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v1 en src space) base dest)
      (PostDn base dest Lb Ld fb gd r)

theorem dn1_claim : DnClaim1H := by
  intro base dest Lb Ld fb gd en src space n r hB hS hM hby hr hf
  obtain ⟨hs0, hse, heL⟩ := hB
  obtain ⟨hp0, hp1, hLd⟩ := hS
  rw [eDn1_eq]
  refine mopRH (vs := [.const (.int space)]) (c := .bits .w32 (BitVec.ofInt 32 space)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 space) ?_
  vnorm FatDn1_subst
  refine u0 (by omega) hp1 (fun h => ?_) (fun h => ?_)
  · exact u1 (fun SA' hSA => by
      subst hSA
      exact entry2 hby heL hM hs0 hse (by omega) (le_refl _) (by omega)
        (by rw [if_pos (show space > 256 from h)]) hr hf)
  · exact entry2 hby heL hM hs0 hse hp0 (by omega) (by omega) (by rw [if_neg (show ¬ space > 256 from h)]) hr hf

/-! ## The closed witnesses: the claim at S1b's stores D2 and D4, every hypothesis decided -/

/-- D2 (census T6): the claim at S1b's store, at fuel `dnBound end`, with v1.1.2's spec value (v1.1.1's equals it there, by the
  kernel), the store meeting its precondition and well formed. -/
theorem dn1_witness_D2 :
    TripleH (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.eD (DNJ.e_v1 DNW.endD2 DNW.srcD2 DNW.spaceD2) DNW.bBD2 DNW.bDD2)
      (PostDn DNW.bBD2 DNW.bDD2 DNW.msgD2.length DNW.destD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2)
        (SRW.byteAt DNW.bDD2 DNW.destD2)
        (DNS.dnSpec (msgOf DNW.bBD2 (SRW.byteAt DNW.bBD2 DNW.msgD2) DNW.endD2) DNW.endD2 DNW.srcD2 DNW.spaceD2)) ∧
    (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.wst2 DNW.msgD2 DNW.destD2 DNW.bBD2 DNW.bDD2) ∧
    Store.WF (DNR.wst2 DNW.msgD2 DNW.destD2 DNW.bBD2 DNW.bDD2) :=
  ⟨dn1_claim _ _ _ _ _ _ _ _ _ (DNS.dnBound DNW.endD2) _ preD2.2.2.1 preD2.2.2.2.1 preD2.2.2.2.2.1 preD2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel), preD2.1, preD2.2.1⟩

/-- D4 (census P092: returns a length and writes a cell ≥ 128): the claim at S1b's store, as D2. -/
theorem dn1_witness_D4 :
    TripleH (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.eD (DNJ.e_v1 endD4 srcD4 spaceD4) bBD4 bDD4)
      (PostDn bBD4 bDD4 msgD4.length destD4.length (SRW.byteAt bBD4 msgD4) (SRW.byteAt bDD4 destD4)
        (DNS.dnSpec (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4)) ∧
    (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.wst2 msgD4 destD4 bBD4 bDD4) ∧
    Store.WF (DNR.wst2 msgD4 destD4 bBD4 bDD4) :=
  ⟨dn1_claim _ _ _ _ _ _ _ _ _ (DNS.dnBound endD4) _ preD4.2.2.1 preD4.2.2.2.1 preD4.2.2.2.2.1 preD4.2.2.2.2.2
    (by decide +kernel) (by decide +kernel), preD4.1, preD4.2.1⟩

end Brownfield.DNV.One

#print axioms Brownfield.DNV.One.walk6
#print axioms Brownfield.DNV.One.entry2
#print axioms Brownfield.DNV.One.eDn1_eq
#print axioms Brownfield.DNV.One.dn1_claim
#print axioms Brownfield.DNV.One.dn1_witness_D2
#print axioms Brownfield.DNV.One.dn1_witness_D4
