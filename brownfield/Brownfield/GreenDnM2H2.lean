/-
  STATUS-vir row 865, part 2 of 2 (PREDICTIONS-MUSL-M2-TERM; DESIGN-MUSL-AGENT-FIX route step 3): the AGENT-WRITTEN fix M2's
  VALUE, TOTAL, with NO hypothesis beyond the caller's contract. v1.1.1's proof (GreenDn1H2, row 860 P5c) needed two: that its
  spec ENDS (`dnSpec1 … n = some r`) and its own COPY clause (`dnFitsS1`). For M2 both are theorems: the walk (`walk6`, by
  induction on walkM2's fuel) carries the slot space.addr as the ROOM LEFT, `sa = cap - |out|`, which block 18's `space -= j`
  keeps, so every label the term copies fits dest by the term's own test (block 16); and the spec ends at `dnBoundM2` by
  row 864's `walkM2_ends`. Hand-written; `eDnM2_eq`'s right-hand side is tools/splice_entry_cv.py's output for M2's term,
  spliced by tools/mk_dn_m2_h.py (never typed; `--check`). Closed witnesses at D1 (census T1, where v1.1.1 writes past dest)
  and D3 (census T2, where v1.1.1 hangs): M2 returns -1 at both, decided by the kernel.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnM2H
import Brownfield.DnSpecM2Ends

namespace Brownfield.DNV.M2
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH mopRH)
open Brownfield.DNV.One (someEq)

/-! ## The walk: block 6 onward, by induction on walkM2's fuel -/

/-- THE WALK. At block 6 with the read offset p, dest holding `out` from its base (dest.addr = |out|), space.addr = sa, the
  room left (`sa = cap - |out|`, |out| ≤ cap), len = ln (−1 while unset): if walkM2 ENDS within n iterations from (p, out, ln)
  with value o, the term RETURNS in PostDn for o. Under `Bytes`, en ≤ Lb, MsgLen, 0 ≤ src, cap ≤ 256 and cap ≤ dest's length.
  No COPY hypothesis: block 16 tests each label against the room left. CPS-free (every exit reaches block 27). -/
theorem walk6 {base dest : Int} {Lb Ld : Nat} {fb gd : Int → Int} {o : Int × List Int} {s_space : BitVec 32}
    {s_end s_src en src cap : Int}
    (hbyte : Bytes base Lb fb) (hLb : en ≤ (Lb : Int)) (hmsg : en ≤ 65535) (hsrc : 0 ≤ src)
    (hc1 : cap ≤ 256) (hroom : cap ≤ (Ld : Int)) :
    ∀ (n : Nat) (p ln : Int) (out : List Int) (R J : BitVec 32) (g : Int → Int) (sa : Int),
      0 ≤ p → p < en → -1 ≤ ln → ln ≤ en + 1 → (ln < 0 → src ≤ p) → (out.length : Int) ≤ cap →
      sa = cap - (out.length : Int) → g = dnPut dest out gd →
      DNS.walkM2 (msgOf base fb en) en src cap n p out ln = some o →
      TDnM2H base dest Lb Ld fb gd o 6 s_space R (BitVec.ofInt 32 sa) (BitVec.ofInt 32 ln) J en src p
        (out.length : Int) s_end s_src g := by
  intro n
  induction n with
  | zero =>
    intro p ln out R J g sa _ _ _ _ _ _ _ _ hw
    simp [DNS.walkM2] at hw
  | succ n ih =>
    intro p ln out R J g sa hp0 hpe hl0 hl1 hls hout hsa hg hw
    have hb := hbyte p hp0 (by omega)
    simp only [DNS.walkM2] at hw
    rw [msgOf_getD base fb en p hp0 hpe] at hw
    refine u6 hp0 (by omega) hb (fun hhi => ?_) (fun hhi => ?_)
    · -- a pointer
      rw [if_pos hhi] at hw
      refine u7 (fun he => ?_) (fun he => ?_)
      · rw [if_pos he] at hw
        exact u8 (someEq hw) hg
      · rw [if_neg he] at hw
        have hb1 := hbyte (p + 1) (by omega) (by omega)
        rw [msgOf_getD base fb en (p + 1) (by omega) (by omega),
          show ((((fb (base + p)).toNat &&& 0x3F) <<< 8 ||| (fb (base + (p + 1))).toNat : Nat) : Int)
            = jOf (fb (base + p)) (fb (base + (p + 1))) from rfl] at hw
        have hj := jOf_lt (fb (base + p)) (fb (base + (p + 1))) hb1.1 hb1.2
        refine u9 (by omega) (by omega) hp0 (by omega) hb hb1 (fun hneg J' hJ' => ?_) (fun hneg J' hJ' => ?_)
        · subst hJ'
          rw [if_pos hneg] at hw
          refine u10 (fun L' hL' => ?_)
          subst hL'
          refine u11 hj.1 (by omega) hp0 (by omega) (fun hge => ?_) (fun hge => ?_)
          · rw [if_pos (show jOf (fb (base + p)) (fb (base + (p + 1))) ≥ p by omega)] at hw
            exact u12 (someEq hw) hg
          · rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ p by omega)] at hw
            refine u13 hj.1 (by omega) (by omega) (fun p' hp' => ?_)
            subst hp'
            refine u26 ?_
            have hsp := hls hneg
            exact ih _ (p + 2 - src) out R _ g sa hj.1 (by omega) (by omega) (by omega)
              (fun h => absurd h (by omega)) hout hsa hg hw
        · subst hJ'
          rw [if_neg hneg] at hw
          refine u11 hj.1 (by omega) hp0 (by omega) (fun hge => ?_) (fun hge => ?_)
          · rw [if_pos (show jOf (fb (base + p)) (fb (base + (p + 1))) ≥ p by omega)] at hw
            exact u12 (someEq hw) hg
          · rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ p by omega)] at hw
            refine u13 hj.1 (by omega) (by omega) (fun p' hp' => ?_)
            subst hp'
            refine u26 ?_
            exact ih _ ln out R _ g sa hj.1 (by omega) hl0 hl1 (fun h => absurd h hneg) hout hsa hg hw
    · -- a label, or the end
      rw [if_neg (fun h => h hhi)] at hw
      refine u14 hp0 (by omega) hb (fun hnz => ?_) (fun hz => ?_)
      · -- a label of b = *p bytes
        rw [if_pos (show (fb (base + p)).toNat ≠ 0 by omega)] at hw
        refine u15 hp0 (by omega) (by omega) (by omega) (by omega) hb (fun hr => ?_) (fun hr => ?_)
        · rw [if_pos (show ((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
              ((fb (base + p)).toNat : Int) + 1 > cap - (out.length : Int) from Or.inl (by omega))] at hw
          exact u17 (someEq hw) hg
        · refine u16 (by omega) (by omega) (by omega) (by omega) (fun hr' => ?_) (fun hr' => ?_)
          · rw [if_pos (show ((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
                ((fb (base + p)).toNat : Int) + 1 > cap - (out.length : Int) from Or.inr (by omega))] at hw
            exact u17 (someEq hw) hg
          · rw [if_neg (show ¬ (((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
                ((fb (base + p)).toNat : Int) + 1 > cap - (out.length : Int)) by omega)] at hw
            refine u18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
            have hP : p + ((fb (base + p)).toNat : Int) + 1 < en := by omega
            refine u19 base dest Lb Ld fb gd o s_space R (BitVec.ofInt 32 (sa - (fb (base + p) + 1))) (BitVec.ofInt 32 ln)
              en src s_end s_src hbyte (p + ((fb (base + p)).toNat : Int) + 1)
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
            have h6 := ih _ ln _ R j g' (sa - (fb (base + p) + 1)) (by omega) hP hl0 hl1 (fun h => by have := hls h; omega)
              (by have := hlen; omega) (by have := hlen; omega) (by rw [hg', hW]) hw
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
  from block 6 with p = src, out = [], len = −1 and space.addr = k (the whole room), whose value is the spec's at fuel n. -/
theorem entry2 {base dest : Int} {Lb Ld : Nat} {fb gd : Int → Int} {S R J : BitVec 32} {E Sr en src space k : Int}
    {n : Nat} {r : Int × List Int}
    (hbyte : Bytes base Lb fb) (hLb : en ≤ (Lb : Int)) (hmsg : en ≤ 65535) (hsrc : 0 ≤ src) (hse : src ≤ en)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 256) (hkd : k ≤ (Ld : Int)) (hk : (if space > 256 then 256 else space) = k)
    (hr : DNS.dnSpecM2 (msgOf base fb en) en src space n = some r) :
    TDnM2H base dest Lb Ld fb gd r 2 S R (BitVec.ofInt 32 k) (BitVec.ofNat Width.w32.n 4294967295) J en src src 0 E Sr gd := by
  refine u2 (fun he => ?_) (fun he => ?_)
  · rw [DNS.dnSpecM2, if_pos (Or.inl he)] at hr
    exact u4 (out := []) (someEq hr) (dnPut_nil dest gd).symm
  · have hb := hbyte src hsrc (by omega)
    refine u3 hsrc (by omega) hb (fun hb0 => ?_) (fun hb0 => ?_)
    · have hns : ¬(src = en ∨ (msgOf base fb en).getD src.toNat 0 = 0) := by
        rw [msgOf_getD base fb en src hsrc (by omega)]
        exact fun h => h.elim he hb0
      rw [DNS.dnSpecM2, if_neg hns, hk] at hr
      refine u5 ?_
      rw [m1_eq]
      exact walk6 hbyte hLb hmsg hsrc hk1 hkd n src (-1) [] R J gd k hsrc (by omega) (le_refl _) (by omega)
        (fun _ => le_refl src) (by simp only [List.length_nil] <;> omega) (by simp only [List.length_nil] <;> omega)
        (dnPut_nil dest gd).symm hr
    · rw [DNS.dnSpecM2, if_pos (Or.inr (by rw [msgOf_getD base fb en src hsrc (by omega)]; exact hb0))] at hr
      exact u4 (out := []) (someEq hr) (dnPut_nil dest gd).symm

set_option maxRecDepth 200000 in
/-- The closed instance is the dispatcher's fix atom applied to block 0's state after one `ofInt 32 space` (the right-hand side
  is tools/splice_entry_cv.py's output for M2's term, spliced by tools/mk_dn_m2_h.py, never typed). -/
theorem eDnM2_eq (base dest en src space : Int) : DNR.eD (e_m2 en src space) base dest =
    .letOp (.m (.ofInt .w32)) [(.const (.int space))] tunit (.app FatDnM2 (.pair (.const (.int 0)) (.pair (.var 0) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap base)) (.pair (.const (.cap dest)) (.pair (.const (.int en)) (.pair (.const (.int src)) (.const (.int 0))))))))))))))))) := rfl

/-! ## THE CLAIM: M2's value, on its spec's value at any fuel; then TOTAL, at walkM2_ends' fuel -/

/-- ROW 865's CLAIM at a fuel. For every base region of bytes holding a message (B1, end ≤ 65,535), every dest region of
  exactly `space` cells (an i32 ≥ 0), and every fuel n at which M2's spec returns r: M2's closed term RETURNS, with r's value,
  leaving dest holding r's cells over its old contents and base unchanged. No COPY hypothesis. -/
def DnClaimM2H : Prop :=
  ∀ (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int) (n : Nat) (r : Int × List Int),
    B1 Lb en src → SpaceOK Ld space → MsgLen en → Bytes base Lb fb →
    DNS.dnSpecM2 (msgOf base fb en) en src space n = some r →
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (e_m2 en src space) base dest)
      (PostDn base dest Lb Ld fb gd r)

theorem dnM2_claim : DnClaimM2H := by
  intro base dest Lb Ld fb gd en src space n r hB hS hM hby hr
  obtain ⟨hs0, hse, heL⟩ := hB
  obtain ⟨hp0, hp1, hLd⟩ := hS
  rw [eDnM2_eq]
  refine mopRH (vs := [.const (.int space)]) (c := .bits .w32 (BitVec.ofInt 32 space)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 space) ?_
  vnorm FatDnM2_subst
  refine u0 (by omega) hp1 (fun h => ?_) (fun h => ?_)
  · exact u1 (fun SA' hSA => by
      subst hSA
      exact entry2 hby heL hM hs0 hse (by omega) (le_refl _) (by omega)
        (by rw [if_pos (show space > 256 from h)]) hr)
  · exact entry2 hby heL hM hs0 hse hp0 (by omega) (by omega) (by rw [if_neg (show ¬ space > 256 from h)]) hr

/-- ROW 865's CLAIM, TOTAL: on B1, dest's size, the message bound and base's bytes ALONE, M2's spec returns some r at
  `dnBoundM2` (row 864's `walkM2_ends`) and M2's closed term RETURNS r's value, dest holding r's cells, base unchanged. -/
def DnTotalM2H : Prop :=
  ∀ (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int),
    B1 Lb en src → SpaceOK Ld space → MsgLen en → Bytes base Lb fb →
    ∃ r, DNS.dnSpecM2 (msgOf base fb en) en src space (DNS.dnBoundM2 src space) = some r ∧
      TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (e_m2 en src space) base dest)
        (PostDn base dest Lb Ld fb gd r)

theorem dnM2_total : DnTotalM2H := by
  intro base dest Lb Ld fb gd en src space hB hS hM hby
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (DNS.walkM2_ends (msgOf base fb en) en src space hB.1)
  exact ⟨r, hr, dnM2_claim base dest Lb Ld fb gd en src space _ r hB hS hM hby hr⟩

/-! ## The closed witnesses: the claim at D1 (census T1) and D3 (census T2), every hypothesis decided -/

/-- M2's spec value at D1, at walkM2_ends' fuel (`getD` only names it; `rD1_some` decides it is returned). -/
def rD1 : Int × List Int :=
  (DNS.dnSpecM2 (msgOf DNW.bBD1 (SRW.byteAt DNW.bBD1 DNW.msgD1) DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1
    (DNS.dnBoundM2 DNW.srcD1 DNW.spaceD1)).getD (0, [])

/-- M2's spec value at D3, as rD1. -/
def rD3 : Int × List Int :=
  (DNS.dnSpecM2 (msgOf DNW.bBD3 (SRW.byteAt DNW.bBD3 DNW.msgD3) DNW.endD3) DNW.endD3 DNW.srcD3 DNW.spaceD3
    (DNS.dnBoundM2 DNW.srcD3 DNW.spaceD3)).getD (0, [])

/-- At D1 (where v1.1.1 writes past dest) and D3 (where v1.1.1 hangs), M2 returns −1. -/
theorem rD_neg1 : rD1.1 = -1 ∧ rD3.1 = -1 := by decide +kernel

/-- D1 (census T1, OVERFLOW): the claim at S1b's store, the store meeting its precondition and well formed. -/
theorem dnM2_witness_D1 :
    TripleH (RegionAt DNW.bBD1 DNW.msgD1.length (SRW.byteAt DNW.bBD1 DNW.msgD1) ∗
        RegionAt DNW.bDD1 DNW.destD1.length (SRW.byteAt DNW.bDD1 DNW.destD1))
      (DNR.eD (e_m2 DNW.endD1 DNW.srcD1 DNW.spaceD1) DNW.bBD1 DNW.bDD1)
      (PostDn DNW.bBD1 DNW.bDD1 DNW.msgD1.length DNW.destD1.length (SRW.byteAt DNW.bBD1 DNW.msgD1)
        (SRW.byteAt DNW.bDD1 DNW.destD1) rD1) ∧
    (RegionAt DNW.bBD1 DNW.msgD1.length (SRW.byteAt DNW.bBD1 DNW.msgD1) ∗
        RegionAt DNW.bDD1 DNW.destD1.length (SRW.byteAt DNW.bDD1 DNW.destD1))
      (DNR.wst2 DNW.msgD1 DNW.destD1 DNW.bBD1 DNW.bDD1) ∧
    Store.WF (DNR.wst2 DNW.msgD1 DNW.destD1 DNW.bBD1 DNW.bDD1) :=
  ⟨dnM2_claim _ _ _ _ _ _ _ _ _ (DNS.dnBoundM2 DNW.srcD1 DNW.spaceD1) _ preD1.2.2.1 preD1.2.2.2.1 preD1.2.2.2.2.1
    preD1.2.2.2.2.2 (by decide +kernel), preD1.1, preD1.2.1⟩

/-- D3 (census T2, HANG: a pointer to itself): the claim at S1b's store, as D1. -/
theorem dnM2_witness_D3 :
    TripleH (RegionAt DNW.bBD3 DNW.msgD3.length (SRW.byteAt DNW.bBD3 DNW.msgD3) ∗
        RegionAt DNW.bDD3 DNW.destD3.length (SRW.byteAt DNW.bDD3 DNW.destD3))
      (DNR.eD (e_m2 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3)
      (PostDn DNW.bBD3 DNW.bDD3 DNW.msgD3.length DNW.destD3.length (SRW.byteAt DNW.bBD3 DNW.msgD3)
        (SRW.byteAt DNW.bDD3 DNW.destD3) rD3) ∧
    (RegionAt DNW.bBD3 DNW.msgD3.length (SRW.byteAt DNW.bBD3 DNW.msgD3) ∗
        RegionAt DNW.bDD3 DNW.destD3.length (SRW.byteAt DNW.bDD3 DNW.destD3))
      (DNR.wst2 DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3) ∧
    Store.WF (DNR.wst2 DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3) :=
  ⟨dnM2_claim _ _ _ _ _ _ _ _ _ (DNS.dnBoundM2 DNW.srcD3 DNW.spaceD3) _ preD3.2.2.1 preD3.2.2.2.1 preD3.2.2.2.2.1
    preD3.2.2.2.2.2 (by decide +kernel), preD3.1, preD3.2.1⟩

end Brownfield.DNV.M2

#print axioms Brownfield.DNV.M2.walk6
#print axioms Brownfield.DNV.M2.entry2
#print axioms Brownfield.DNV.M2.eDnM2_eq
#print axioms Brownfield.DNV.M2.dnM2_claim
#print axioms Brownfield.DNV.M2.dnM2_total
#print axioms Brownfield.DNV.M2.rD_neg1
#print axioms Brownfield.DNV.M2.dnM2_witness_D1
#print axioms Brownfield.DNV.M2.dnM2_witness_D3
