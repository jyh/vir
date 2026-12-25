/-
  STATUS-vir row 860 P5c, part 1 of 2 (PREDICTIONS-MUSL-ITEM5-P5C; PRICE-MUSL-ITEM5 (a) row P5c): musl v1.1.1's __dn_expand
  over its HARDENED term (TL_dn_expand_mcvj.lean; cut_planner `dn_v1_j`, the same T flags as v1.1.2's), in the TOTAL form
  (`TripleH`, Brownfield/TripleH.lean): the statement layer (the chain of 27 tested blocks and the default, `splitN 54`; the
  state `sDn1`, one binder per slot of T's layout, 13 after the tag, kinds read from T's initial tuple), the copy loop (blocks
  19-21: S2's `d21`-`d23` ported) and every other block in CPS, one declaration each.
  Each v1.1.1 block is its v1.1.2 counterpart under the slot map, differing ONLY in its jump targets (tools/block_armdiff.py,
  15 pairs read before this file), except block 16 (`j > space`: a signed 32-bit test of j against the clamped space held in
  slot space.addr, where v1.1.2 tests `j > dend - dest` in 64 bits) and the entry (no `dend`: space is clamped to 256 by a
  store, and nothing probes dest before the walk). So the proof text is v1.1.2's (GreenDnJH2-4) under the map
  b4→b3, b5→b4, b6→b5, b8→b6, b9→b7, b10→b8, b11→b9, b12→b10, b13→b11, b14→b12, b15→b13, b16→b14, b17→b15, b18→b16,
  b19→b17, b20→b18, b21→b19, b22→b20, b23→b21, b24→b22, b25→b23, b26→b24, b27→b25, b28→b26, b31→b27 (v1.1.2's b7 and b29,
  the counter, have no counterpart). Hand-written. Namespace Brownfield.DNV.One, nested in DNV: v1.1.2's read-backs resolve.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnJH4

namespace Brownfield.DNV.One
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH enterH enter_defaultH ite_casesH jump_congrH mopRH ret_rule'H)
open Brownfield.DNV.Tot (letIte_casesH)

def DlDn1 : Tm₂ := raiseT dn_expand_mcvj_body
def FatDn1 : Atom₂ := .fix tunit tunit DlDn1

/-- T's dispatcher for musl v1.1.1 is a `chain` of 27 tested blocks and a default (kernel-checked, every tag). -/
theorem dn1_chain : dn_expand_mcvj_body =
    chain 0 (splitN 54 dn_expand_mcvj_body).1 (splitN 54 dn_expand_mcvj_body).2 := rfl
example : (splitN 54 dn_expand_mcvj_body).1.length = 27 := rfl

/-- The default (block 27, `return`) is v1.1.2's: `ret retval`. -/
theorem dn1_default : (splitN 54 dn_expand_mcvj_body).2 = dRetDn := rfl

theorem FatDn1_subst (k : Nat) (v : Atom₂) : Atom.subst FatDn1 k v = FatDn1 :=
  Atom.subst_wfB FatDn1 v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, then one component per slot of T's layout (param space, slot retval, slot space.addr, slot len, slot j,
  off end.addr, off src.addr, off p, off dest.addr, cap base, cap dest, poff end, poff src). -/
def sDn1 (n : Nat) (s_space : BitVec 32) (s_retval : BitVec 32) (s_space_addr : BitVec 32) (s_len : BitVec 32)
    (s_j : BitVec 32) (s_end_addr : Int) (s_src_addr : Int) (s_p : Int) (s_dest_addr : Int) (base : Int) (dest : Int)
    (s_end : Int) (s_src : Int) : Atom₂ :=
  .pair (.const (.int n)) (.pair (.const (.bits .w32 s_space)) (.pair (.const (.bits .w32 s_retval))
    (.pair (.const (.bits .w32 s_space_addr)) (.pair (.const (.bits .w32 s_len)) (.pair (.const (.bits .w32 s_j))
    (.pair (.const (.int s_end_addr)) (.pair (.const (.int s_src_addr)) (.pair (.const (.int s_p))
    (.pair (.const (.int s_dest_addr)) (.pair (.const (.cap base)) (.pair (.const (.cap dest))
    (.pair (.const (.int s_end)) (.pair (.const (.int s_src)) (.const (.int 0)))))))))))))))

/-- The TOTAL value triple from block n's entry, with dest's current contents g (v1.1.2's `TDnH`, v1.1.1's state). -/
def TDn1H (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int) (n : Nat)
    (s_space s_retval s_space_addr s_len s_j : BitVec 32) (s_end_addr s_src_addr s_p s_dest_addr s_end s_src : Int)
    (g : Int → Int) : Prop :=
  TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld g)
    (.app FatDn1 (sDn1 n s_space s_retval s_space_addr s_len s_j s_end_addr s_src_addr s_p s_dest_addr base dest s_end s_src))
    (PostDn base dest Lb Ld fb gd o)

theorem goDn1H {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatDn1)) = some (.const (.int t)))
    (hb : (splitN 54 dn_expand_mcvj_body).1[t]? = some c)
    (h : TripleH P (((raiseT c).subst 0 v).subst 0 FatDn1) Q) : TripleH P (.app FatDn1 a) Q :=
  enterH t dn1_chain ha hv hb h

theorem goRDn1H {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatDn1)) = some (.const (.int 27)))
    (h : TripleH P (((raiseT dRetDn).subst 0 v).subst 0 FatDn1) Q) : TripleH P (.app FatDn1 a) Q := by
  rw [← dn1_default] at h
  exact enter_defaultH 27 dn1_chain ha hv rfl h

theorem jDn1H {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : TripleH P (.app FatDn1 a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : TripleH P (.app FatDn1 a) Q :=
  jump_congrH h ha ha'

/-! ## Helpers: the Option the spec returns, the two new read-backs, T's 256 -/

/-- The spec returned `some a` and the claim names `some b`: then b is a. -/
theorem someEq {α : Type} {a b : α} (h : some a = some b) : b = a := (Option.some.inj h).symm

/-- b16: `space < j` (signed 32), both in the i32 range. -/
theorem slt32 {a b : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b) (hb2 : b < 2147483648) :
    (BitVec.ofInt 32 a).slt (BitVec.ofInt 32 b) = decide (a < b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, toInt32 ha1 ha2, toInt32 hb1 hb2]

/-- b0: `256 < space` (signed 32). -/
theorem slt256 {a : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) :
    (BitVec.ofNat 32 256).slt (BitVec.ofInt 32 a) = decide (256 < a) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, toInt32 ha1 ha2,
    show (BitVec.ofNat 32 256).toInt = 256 by decide]

/-- T's clamp constant 256, as `ofInt`. -/
theorem c256_eq : (BitVec.ofNat Width.w32.n 256 : BitVec 32) = BitVec.ofInt 32 256 := by decide

/-! ## Block 27, the return -/

section
variable (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int)

/-- Block 27 (`return`): `ret retval` into PostDn, retval holding o's return value and dest o's cells over gd. -/
theorem u27 (s_space s_space_addr s_len s_j : BitVec 32) (s_end_addr s_src_addr s_p s_dest_addr s_end s_src : Int) :
    TDn1H base dest Lb Ld fb gd o 27 s_space (BitVec.ofInt 32 o.1) s_space_addr s_len s_j s_end_addr s_src_addr s_p
      s_dest_addr s_end s_src (dnPut dest o.2 gd) := by
  unfold TDn1H; refine goRDn1H rfl rfl ?_; unfold dRetDn
  vrunVJH FatDn1_subst; exact ret_rule'H rfl (fun _ h => ⟨rfl, h⟩)

end

/-! ## The copy loop (blocks 19-21): S2's `d21`-`d23`, the jump after the label to block 25 -/

section
variable (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int)
  (s_space s_retval s_space_addr s_len : BitVec 32) (s_end_addr s_src_addr : Int) (s_end s_src : Int)

/-- Block 20 (`while.body`, `*dest++ = *++p`): base's cell p + 1 and its poison join, the store at dest's cell d, then
  block 19 with p + 1 and d + 1; in CPS. -/
theorem u20 (J : BitVec 32) (p d : Int) (g : Int → Int) (hp0 : 0 ≤ p) (hpL : p + 1 < (Lb : Int)) (hd0 : 0 ≤ d)
    (hdL : d < (Ld : Int)) (hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255)
    (H19 : ∀ g' : Int → Int, g' = Function.update g (dest + d) (fb (base + (p + 1))) →
      TDn1H base dest Lb Ld fb gd o 19 s_space s_retval s_space_addr s_len J s_end_addr s_src_addr (p + 1) (d + 1) s_end s_src g') :
    TDn1H base dest Lb Ld fb gd o 20 s_space s_retval s_space_addr s_len J s_end_addr s_src_addr p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 20 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (H19 _ (by
    show Function.update g (dest + d) ((BitVec.ofInt 8 (fb (base + (p + 1)))).toNat : Int) = _
    rw [toNat8 hb.1 hb.2, Int.toNat_of_nonneg hb.1])) rfl rfl

/-- Block 21 (`while.end`, `*dest++ = *++p ? '.' : 0`): block 20's read and store with the ternary between them, then
  block 25 with p + 1 and d + 1; in CPS. -/
theorem u21 (J : BitVec 32) (p d : Int) (g : Int → Int) (hp0 : 0 ≤ p) (hpL : p + 1 < (Lb : Int)) (hd0 : 0 ≤ d)
    (hdL : d < (Ld : Int)) (hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255)
    (H25 : ∀ g' : Int → Int, g' = Function.update g (dest + d) (dnTail (fb (base + (p + 1)))) →
      TDn1H base dest Lb Ld fb gd o 25 s_space s_retval s_space_addr s_len J s_end_addr s_src_addr (p + 1) (d + 1) s_end s_src g') :
    TDn1H base dest Lb Ld fb gd o 21 s_space s_retval s_space_addr s_len J s_end_addr s_src_addr p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 21 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine letIte_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hnz : fb (base + (p + 1)) ≠ 0 := zt_ne (b := fb (base + (p + 1))) hc
    vrunVJH FatDn1_subst
    refine letIte_casesH rfl rfl (fun hc' => ?_) (fun hc' => ?_)
    · vrunVJH FatDn1_subst
      exact jDn1H (H25 _ (by rw [dnTail, if_pos hnz] <;> first | rfl | (congr 1; decide))) rfl rfl
    · exact absurd (hc.symm.trans hc') (by decide)
  · have hz : fb (base + (p + 1)) = 0 := zt_eq (b := fb (base + (p + 1))) hb.1 hb.2 hc
    vrunVJH FatDn1_subst
    refine letIte_casesH rfl rfl (fun hc' => ?_) (fun hc' => ?_)
    · exact absurd (hc.symm.trans hc') (by decide)
    · vrunVJH FatDn1_subst
      exact jDn1H (H25 _ (by rw [dnTail, if_neg (fun h => h hz)] <;> first | rfl | (congr 1; decide))) rfl rfl

/-- THE COPY LOOP: from block 19 (`while.cond`, `--j`) with k + 1 trips left (j = k + 1 < 2^31), p the label's read offset
  and dest holding `w` (d = its length), the loop copies base's cells p + 1, …, p + k (block 20, k times), stores the tail of
  base's cell P = p + k + 1 (block 21), and reaches block 25 with p = P, d = D = d + k + 1 and dest holding
  W = w ++ those cells ++ [the tail]. By induction on k; j's checked decrement by hand (`decNsw32`). S2's `d21`, ported. -/
theorem u19 (hbyte : Bytes base Lb fb) (P D : Int) (W : List Int) (hPL : P < (Lb : Int)) (hDL : D ≤ (Ld : Int))
    (H25 : ∀ (j : BitVec 32) (p' d' : Int) (g : Int → Int), p' = P → d' = D → g = dnPut dest W gd →
      TDn1H base dest Lb Ld fb gd o 25 s_space s_retval s_space_addr s_len j s_end_addr s_src_addr p' d' s_end s_src g) :
    ∀ (k : Nat) (J : BitVec 32) (p d : Int) (w : List Int) (g : Int → Int),
      k + 1 = J.toNat → J.toNat < 2147483648 → p + k + 1 = P → d + k + 1 = D → (w.length : Int) = d → 0 ≤ p →
      w ++ dnCells base p fb k ++ [dnTail (fb (base + P))] = W → g = dnPut dest w gd →
      TDn1H base dest Lb Ld fb gd o 19 s_space s_retval s_space_addr s_len J s_end_addr s_src_addr p d s_end s_src g := by
  intro k
  induction k with
  | zero =>
    intro J p d w g hk hJ hP hD hw hp0 hW hg
    have hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255 := hbyte (p + 1) (by omega) (by omega)
    unfold TDn1H; refine goDn1H 19 rfl rfl rfl ?_; vrunVJH FatDn1_subst
    refine mopRH (vs := [.const (.bits .w32 J), .const (.bits .w32 (BitVec.ofNat Width.w32.n 4294967295))])
      (c := .bits .w32 (J + 4294967295#32)) rfl
      (by rw [constsOf_two, Option.bind_some]; exact decNsw32 J (by omega) (by omega)) ?_
    vrunVJH FatDn1_subst
    refine jDn1H (u21 base dest Lb Ld fb gd o s_space s_retval s_space_addr s_len s_end_addr s_src_addr s_end s_src
      _ p d g hp0 (by omega) (by omega) (by omega) hb (fun g' hg' => H25 _ _ _ g' (by omega) (by omega) ?_)) rfl rfl
    rw [hg', hg, ← hW, show P = p + 1 by omega]
    simp only [dnCells, List.append_nil]
    exact (dnPut_snoc dest w gd _ hw).symm
  | succ k ih =>
    intro J p d w g hk hJ hP hD hw hp0 hW hg
    have hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255 := hbyte (p + 1) (by omega) (by omega)
    unfold TDn1H; refine goDn1H 19 rfl rfl rfl ?_; vrunVJH FatDn1_subst
    refine mopRH (vs := [.const (.bits .w32 J), .const (.bits .w32 (BitVec.ofNat Width.w32.n 4294967295))])
      (c := .bits .w32 (J + 4294967295#32)) rfl
      (by rw [constsOf_two, Option.bind_some]; exact decNsw32 J (by omega) (by omega)) ?_
    vrunVJH FatDn1_subst
    refine jDn1H (u20 base dest Lb Ld fb gd o s_space s_retval s_space_addr s_len s_end_addr s_src_addr s_end s_src
      _ p d g hp0 (by omega) (by omega) (by omega) hb (fun g' hg' => ih _ (p + 1) (d + 1) (w ++ [fb (base + (p + 1))]) g'
        ?_ ?_ (by omega) (by omega) ?_ (by omega) ?_ ?_)) rfl rfl
    · show k + 1 = (J + 4294967295#32).toNat
      rw [toNat_dec32 J (by omega)]; omega
    · rw [toNat_dec32 J (by omega)]; omega
    · simp only [List.length_append, List.length_singleton]; omega
    · rw [dnCells_succ] at hW
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hW
    · rw [hg', hg]; exact (dnPut_snoc dest w gd _ hw).symm

end

/-! ## The walk's and the entry's blocks, in CPS (one declaration each) -/

section
variable {base dest : Int} {Lb Ld : Nat} {fb gd : Int → Int} {o : Int × List Int} {s_space : BitVec 32} {s_end s_src : Int}

/-- Block 27 with retval −1: o is (−1, out) and dest holds out. -/
theorem uM1 {R SA L J : BitVec 32} {EA SrA p d : Int} {out : List Int} {g : Int → Int}
    (hR : R = BitVec.ofInt 32 (-1)) (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn1H base dest Lb Ld fb gd o 27 s_space R SA L J EA SrA p d s_end s_src g := by
  subst hR ho hg
  exact u27 base dest Lb Ld fb gd (-1, out) s_space SA L J EA SrA p d s_end s_src

/-- Block 4 (`if.then2`, src = end or `!*src`): retval := −1. -/
theorem u4 {R SA L J : BitVec 32} {EA SrA p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn1H base dest Lb Ld fb gd o 4 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 4 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (uM1 m1_eq ho hg) rfl rfl

/-- Block 8 (`if.then8`, p + 1 = end): retval := −1. -/
theorem u8 {R SA L J : BitVec 32} {EA SrA p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn1H base dest Lb Ld fb gd o 8 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 8 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (uM1 m1_eq ho hg) rfl rfl

/-- Block 12 (`if.then26`, j ≥ end): retval := −1. -/
theorem u12 {R SA L J : BitVec 32} {EA SrA p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn1H base dest Lb Ld fb gd o 12 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 12 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (uM1 m1_eq ho hg) rfl rfl

/-- Block 17 (`if.then41`, no room for the label): retval := −1. -/
theorem u17 {R SA L J : BitVec 32} {EA SrA p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn1H base dest Lb Ld fb gd o 17 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 17 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (uM1 m1_eq ho hg) rfl rfl

/-- Block 5 (`if.end3`): on to block 6. -/
theorem u5 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H : TDn1H base dest Lb Ld fb gd o 6 s_space R SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 5 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 5 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H H rfl rfl

/-- Block 18 (`if.end42`): on to the copy loop's block 19. -/
theorem u18 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H : TDn1H base dest Lb Ld fb gd o 19 s_space R SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 18 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 18 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H H rfl rfl

/-- Block 25 (`if.end60`): on to block 26. -/
theorem u25 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H : TDn1H base dest Lb Ld fb gd o 26 s_space R SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 25 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 25 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H H rfl rfl

/-- Block 26 (`if.end61`): back to block 6 (`for (;;)`). -/
theorem u26 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H : TDn1H base dest Lb Ld fb gd o 6 s_space R SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 26 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 26 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H H rfl rfl

/-- Block 6 (`for.cond`, `*p & 0xc0`): base's cell p and its poison join; block 7 (a pointer), else block 14. -/
theorem u6 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int} (hp0 : 0 ≤ p) (hpL : p < (Lb : Int))
    (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (H7 : (fb (base + p)).toNat &&& 192 ≠ 0 →
      TDn1H base dest Lb Ld fb gd o 7 s_space R SA L J EA SrA p d s_end s_src g)
    (H14 : (fb (base + p)).toNat &&& 192 = 0 →
      TDn1H base dest Lb Ld fb gd o 14 s_space R SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 6 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 6 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H7 (by have h := (hi_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl
  · exact jDn1H (H14 (by have h := (hi_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl

/-- Block 7 (`if.then5`, `p + 1 == end`): block 8, else block 9. -/
theorem u7 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H8 : p + 1 = EA → TDn1H base dest Lb Ld fb gd o 8 s_space R SA L J EA SrA p d s_end s_src g)
    (H9 : p + 1 ≠ EA → TDn1H base dest Lb Ld fb gd o 9 s_space R SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 7 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 7 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H8 (by simpa using hc)) rfl rfl
  · exact jDn1H (H9 (by simpa using hc)) rfl rfl

/-- Block 9 (`if.end9`): cells p and p + 1, j := `((p[0] & 0x3f) << 8) | p[1]`, then `len < 0`: block 10, else block 11;
  j is `jOf` of the two cells. -/
theorem u9 {R SA J : BitVec 32} {EA SrA ln p d : Int} {g : Int → Int} (hl1 : -2147483648 ≤ ln) (hl2 : ln < 2147483648)
    (hp0 : 0 ≤ p) (hpL : p + 1 < (Lb : Int)) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (hb1 : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255)
    (H10 : ln < 0 → ∀ J' : BitVec 32, J' = BitVec.ofInt 32 (jOf (fb (base + p)) (fb (base + (p + 1)))) →
      TDn1H base dest Lb Ld fb gd o 10 s_space R SA (BitVec.ofInt 32 ln) J' EA SrA p d s_end s_src g)
    (H11 : ¬ ln < 0 → ∀ J' : BitVec 32, J' = BitVec.ofInt 32 (jOf (fb (base + p)) (fb (base + (p + 1)))) →
      TDn1H base dest Lb Ld fb gd o 11 s_space R SA (BitVec.ofInt 32 ln) J' EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 9 s_space R SA (BitVec.ofInt 32 ln) J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 9 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H10 (of_decide_eq_true ((slt0 hl1 hl2).symm.trans hc)) _
      (by first | exact ptrJ hb.1 hb.2 hb1.1 hb1.2 | (simp only [Int.add_zero]; exact ptrJ hb.1 hb.2 hb1.1 hb1.2))) rfl rfl
  · exact jDn1H (H11 (of_decide_eq_false ((slt0 hl1 hl2).symm.trans hc)) _
      (by first | exact ptrJ hb.1 hb.2 hb1.1 hb1.2 | (simp only [Int.add_zero]; exact ptrJ hb.1 hb.2 hb1.1 hb1.2))) rfl rfl

/-- Block 10 (`if.then16`): len := `trunc (ofInt 64 (p + 2 − src))`, then block 11. -/
theorem u10 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H11 : ∀ L' : BitVec 32, L' = BitVec.ofInt 32 (p + 2 - SrA) →
      TDn1H base dest Lb Ld fb gd o 11 s_space R SA L' J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 10 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 10 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (H11 _ (by exact trunc64 _)) rfl rfl

/-- Block 11 (`if.end19`, `j >= end − base`, signed 64): block 12, else block 13. -/
theorem u11 {R SA L : BitVec 32} {EA SrA jn p d : Int} {g : Int → Int} (hj0 : 0 ≤ jn) (hj1 : jn < 2147483648)
    (he0 : 0 ≤ EA) (he1 : EA < 2147483648)
    (H12 : EA ≤ jn → TDn1H base dest Lb Ld fb gd o 12 s_space R SA L (BitVec.ofInt 32 jn) EA SrA p d s_end s_src g)
    (H13 : ¬ EA ≤ jn → TDn1H base dest Lb Ld fb gd o 13 s_space R SA L (BitVec.ofInt 32 jn) EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 11 s_space R SA L (BitVec.ofInt 32 jn) EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 11 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H12 (by
      have h := of_decide_eq_true ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl
  · exact jDn1H (H13 (by
      have h := of_decide_eq_false ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl

/-- Block 13 (`if.end27`, `p = base + j`): j's `sext` and `toIntS` by hand, movechk's probe of base's cell j − 1 unless
  j = 0, then block 26 with p = j. -/
theorem u13 {R SA L : BitVec 32} {EA SrA jn p d : Int} {g : Int → Int} (hj0 : 0 ≤ jn) (hjL : jn ≤ (Lb : Int))
    (hj1 : jn < 2147483648)
    (H26 : ∀ p' : Int, p' = jn →
      TDn1H base dest Lb Ld fb gd o 26 s_space R SA L (BitVec.ofInt 32 jn) EA SrA p' d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 13 s_space R SA L (BitVec.ofInt 32 jn) EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 13 rfl rfl rfl ?_; vnorm FatDn1_subst
  refine mopRH (vs := [.const (.bits .w32 (BitVec.ofInt 32 jn))]) (c := .bits .w64 (BitVec.ofInt 64 jn)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
  vnorm FatDn1_subst
  refine mopRH (vs := [.const (.bits .w64 (BitVec.ofInt 64 jn))]) (c := .int jn) rfl
    (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
  vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H26 _ (by omega)) rfl rfl
  · have hj : jn ≠ 0 := by simpa using hc
    vrunVJH FatDn1_subst
    exact jDn1H (H26 _ (by omega)) rfl rfl

/-- Block 14 (`if.else`, `*p`): base's cell p again; block 15 (a label), else block 22 (the end). -/
theorem u14 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int} (hp0 : 0 ≤ p) (hpL : p < (Lb : Int))
    (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (H15 : fb (base + p) ≠ 0 → TDn1H base dest Lb Ld fb gd o 15 s_space R SA L J EA SrA p d s_end s_src g)
    (H22 : fb (base + p) = 0 → TDn1H base dest Lb Ld fb gd o 22 s_space R SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 14 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 14 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H15 (by have h := (z8_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl
  · exact jDn1H (H22 (by have h := (z8_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl

/-- Block 15 (`if.then30`, `j = *p + 1; j >= end − p`): the checked add by hand; block 17, else block 16, j := b + 1. -/
theorem u15 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int} (hp0 : 0 ≤ p) (hpL : p < (Lb : Int)) (he0 : 0 ≤ EA)
    (he1 : EA < 2147483648) (hpe : p ≤ EA) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (H17 : EA - p ≤ fb (base + p) + 1 → TDn1H base dest Lb Ld fb gd o 17 s_space R SA L
      (BitVec.ofInt 32 (fb (base + p) + 1)) EA SrA p d s_end s_src g)
    (H16 : ¬ EA - p ≤ fb (base + p) + 1 → TDn1H base dest Lb Ld fb gd o 16 s_space R SA L
      (BitVec.ofInt 32 (fb (base + p) + 1)) EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 15 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 15 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine mopRH (vs := [.const (.bits .w32 ((BitVec.ofInt 8 (fb (base + p))).setWidth 32)),
      .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))])
    (c := .bits .w32 (BitVec.ofInt 32 (fb (base + p) + 1))) rfl
    (by rw [constsOf_two, Option.bind_some]; exact addNswZ1 hb.1 hb.2) ?_
  vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H17 (by
      have h := of_decide_eq_true ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl
  · exact jDn1H (H16 (by
      have h := of_decide_eq_false ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl

/-- Block 16 (`lor.lhs.false38`, `j > space`, signed 32, space the CLAMPED space in slot space.addr): block 17, else block
  18. The one walk block with no v1.1.2 counterpart under the map (v1.1.2's b18 tests `j > dend − dest` in 64 bits). -/
theorem u16 {R L : BitVec 32} {EA SrA jn cp p d : Int} {g : Int → Int} (hj0 : -2147483648 ≤ jn) (hj1 : jn < 2147483648)
    (hc0 : -2147483648 ≤ cp) (hc1 : cp < 2147483648)
    (H17 : cp < jn →
      TDn1H base dest Lb Ld fb gd o 17 s_space R (BitVec.ofInt 32 cp) L (BitVec.ofInt 32 jn) EA SrA p d s_end s_src g)
    (H18 : ¬ cp < jn →
      TDn1H base dest Lb Ld fb gd o 18 s_space R (BitVec.ofInt 32 cp) L (BitVec.ofInt 32 jn) EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 16 s_space R (BitVec.ofInt 32 cp) L (BitVec.ofInt 32 jn) EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 16 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H17 (of_decide_eq_true ((slt32 hc0 hc1 hj0 hj1).symm.trans hc))) rfl rfl
  · exact jDn1H (H18 (of_decide_eq_false ((slt32 hc0 hc1 hj0 hj1).symm.trans hc))) rfl rfl

/-- Block 22 (`if.else50`, the zero byte; `len < 0`): block 23, else block 24. -/
theorem u22 {R SA J : BitVec 32} {EA SrA ln p d : Int} {g : Int → Int} (hl1 : -2147483648 ≤ ln) (hl2 : ln < 2147483648)
    (H23 : ln < 0 → TDn1H base dest Lb Ld fb gd o 23 s_space R SA (BitVec.ofInt 32 ln) J EA SrA p d s_end s_src g)
    (H24 : ¬ ln < 0 → TDn1H base dest Lb Ld fb gd o 24 s_space R SA (BitVec.ofInt 32 ln) J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 22 s_space R SA (BitVec.ofInt 32 ln) J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 22 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H23 (of_decide_eq_true ((slt0 hl1 hl2).symm.trans hc))) rfl rfl
  · exact jDn1H (H24 (of_decide_eq_false ((slt0 hl1 hl2).symm.trans hc))) rfl rfl

/-- Block 23 (`if.then53`): len := `trunc (ofInt 64 (p + 1 − src))`, then block 24. -/
theorem u23 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H24 : ∀ L' : BitVec 32, L' = BitVec.ofInt 32 (p + 1 - SrA) →
      TDn1H base dest Lb Ld fb gd o 24 s_space R SA L' J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 23 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 23 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (H24 _ (by exact trunc64 _)) rfl rfl

/-- Block 24 (`if.end59`): retval := len, then block 27. -/
theorem u24 {R SA L J : BitVec 32} {EA SrA p d : Int} {g : Int → Int}
    (H27 : TDn1H base dest Lb Ld fb gd o 27 s_space L SA L J EA SrA p d s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 24 s_space R SA L J EA SrA p d s_end s_src g := by
  unfold TDn1H; refine goDn1H 24 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H H27 rfl rfl

/-- Block 0 (entry, `256 < space`, signed 32): block 1, else block 2; both jumps write space.addr := space, len := −1 (T's
  4294967295), end.addr := end, src.addr := src, p := src, and 0 to retval, j and dest.addr. -/
theorem u0 {R SA L J : BitVec 32} {EA SrA P DA sp : Int} {g : Int → Int}
    (hs0 : -2147483648 ≤ sp) (hs1 : sp < 2147483648)
    (H1 : 256 < sp → TDn1H base dest Lb Ld fb gd o 1 (BitVec.ofInt 32 sp) (BitVec.ofNat Width.w32.n 0) (BitVec.ofInt 32 sp)
      (BitVec.ofNat Width.w32.n 4294967295) (BitVec.ofNat Width.w32.n 0) s_end s_src s_src 0 s_end s_src g)
    (H2 : ¬ 256 < sp → TDn1H base dest Lb Ld fb gd o 2 (BitVec.ofInt 32 sp) (BitVec.ofNat Width.w32.n 0) (BitVec.ofInt 32 sp)
      (BitVec.ofNat Width.w32.n 4294967295) (BitVec.ofNat Width.w32.n 0) s_end s_src s_src 0 s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 0 (BitVec.ofInt 32 sp) R SA L J EA SrA P DA s_end s_src g := by
  unfold TDn1H; refine goDn1H 0 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H1 (of_decide_eq_true ((slt256 hs0 hs1).symm.trans hc))) rfl rfl
  · exact jDn1H (H2 (of_decide_eq_false ((slt256 hs0 hs1).symm.trans hc))) rfl rfl

/-- Block 1 (`if.then`, `space = 256`): space.addr := 256, then block 2. -/
theorem u1 {S R SA L J : BitVec 32} {EA SrA P DA : Int} {g : Int → Int}
    (H2 : ∀ SA' : BitVec 32, SA' = BitVec.ofInt 32 256 →
      TDn1H base dest Lb Ld fb gd o 2 S R SA' L J EA SrA P DA s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 1 S R SA L J EA SrA P DA s_end s_src g := by
  unfold TDn1H; refine goDn1H 1 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  exact jDn1H (H2 _ c256_eq) rfl rfl

/-- Block 2 (`if.end`, `p == end`): block 4, else block 3. -/
theorem u2 {S R SA L J : BitVec 32} {EA SrA P DA : Int} {g : Int → Int}
    (H4 : P = EA → TDn1H base dest Lb Ld fb gd o 4 S R SA L J EA SrA P DA s_end s_src g)
    (H3 : P ≠ EA → TDn1H base dest Lb Ld fb gd o 3 S R SA L J EA SrA P DA s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 2 S R SA L J EA SrA P DA s_end s_src g := by
  unfold TDn1H; refine goDn1H 2 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H4 (by simpa using hc)) rfl rfl
  · exact jDn1H (H3 (by simpa using hc)) rfl rfl

/-- Block 3 (`lor.lhs.false`, `!*p`): base's cell p and its poison join; block 5 (a nonzero byte), else block 4. -/
theorem u3 {S R SA L J : BitVec 32} {EA SrA P DA : Int} {g : Int → Int} (hp0 : 0 ≤ P) (hpL : P < (Lb : Int))
    (hb : 0 ≤ fb (base + P) ∧ fb (base + P) ≤ 255)
    (H5 : fb (base + P) ≠ 0 → TDn1H base dest Lb Ld fb gd o 5 S R SA L J EA SrA P DA s_end s_src g)
    (H4 : fb (base + P) = 0 → TDn1H base dest Lb Ld fb gd o 4 S R SA L J EA SrA P DA s_end s_src g) :
    TDn1H base dest Lb Ld fb gd o 3 S R SA L J EA SrA P DA s_end s_src g := by
  unfold TDn1H; refine goDn1H 3 rfl rfl rfl ?_; vrunVJH FatDn1_subst
  refine ite_casesH rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn1H (H5 (by have h := (z8_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl
  · exact jDn1H (H4 (by have h := (z8_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl

end

end Brownfield.DNV.One

#print axioms Brownfield.DNV.One.dn1_chain
#print axioms Brownfield.DNV.One.someEq
#print axioms Brownfield.DNV.One.slt32
#print axioms Brownfield.DNV.One.slt256
#print axioms Brownfield.DNV.One.u27
#print axioms Brownfield.DNV.One.u20
#print axioms Brownfield.DNV.One.u21
#print axioms Brownfield.DNV.One.u19
#print axioms Brownfield.DNV.One.u6
#print axioms Brownfield.DNV.One.u9
#print axioms Brownfield.DNV.One.u11
#print axioms Brownfield.DNV.One.u13
#print axioms Brownfield.DNV.One.u15
#print axioms Brownfield.DNV.One.u16
#print axioms Brownfield.DNV.One.u0
#print axioms Brownfield.DNV.One.u3
