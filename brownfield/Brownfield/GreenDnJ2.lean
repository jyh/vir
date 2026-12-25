/-
  STATUS-vir row 844 (PREDICTIONS-DN-S2; PRICE-MUSL-DN-0B stage S2, ADDENDUM 1's design): musl v1.1.2's INNER COPY LOOP over its
  hardened term (`while (--j) *dest++ = *++p; *dest++ = *++p ? '.' : 0;`, T's blocks 21 while.cond, 22 while.body, 23
  while.end), in GreenDnJ's `TDn` form, dest's contents `dnPut` of the cells written so far.
  The template is strlcpy's hardened block-3 lemmas (GreenStrlcpyCvJ1 `s2`, GreenStrlcpyCvJV1 `s2V`) under ADDENDUM 1's derived
  map (p → src, dest → dst, base's region → src's, dest's region → dst's), with its three edits:
  - the read is at `p + 1` (pre-increment), so the byte fact is taken at base's cell p + 1;
  - the NUL tail is dropped: block 22 jumps back to block 21 untested, and the copy ends by the COUNT alone;
  - the counter j is a CHECKED i32 (`chk addNsw .w32`), stepped by hand (`decNsw32`) from its range fact j < 2^31.
  Block 23 is block 22 plus the ternary: the byte after the label is read and '.' (46) or 0 is stored (`dnTail`); its two
  `let … := if … then ret … else ret …` statements are split by `letIte_cases` (StepW4's rules, one Boolean for both).
  `d21` is the loop by induction on j's trips; `d22` and `d23` are its blocks in CPS (one declaration each: PRICE-MUSL-DN-0B
  FLAGGED both). ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnJ
import Brownfield.S2B.StepW4

namespace Brownfield.DNV
open VIRC VIRL1 VIRL2

/-! ## Helpers: the checked decrement, the tail's test read back, the let-bound branch, the cells -/

/-- `add nsw i32 j, -1` at j ≥ 1 below 2^31: no overflow, and the result is the wrapping `j + 4294967295`. -/
theorem decNsw32 (J : BitVec 32) (h1 : 1 ≤ J.toNat) (h2 : J.toNat < 2147483648) :
    (MOp.chk .addNsw .w32).apply [.bits .w32 J, .bits .w32 (BitVec.ofNat Width.w32.n 4294967295)]
      = some (.bits .w32 (J + 4294967295#32)) := by
  have hJ : J.toInt = (J.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [Nat.reducePow]; split <;> omega
  have hm : (BitVec.ofNat Width.w32.n 4294967295).toInt = -1 := by decide
  have hf : VIRL2.fitsS 32 (J.toInt + (BitVec.ofNat Width.w32.n 4294967295).toInt) = true := by
    rw [hJ, hm]; simp only [VIRL2.fitsS, decide_eq_true_eq]; omega
  show (if VIRL2.fitsS 32 (J.toInt + (BitVec.ofNat Width.w32.n 4294967295).toInt) = true
      then some (J + BitVec.ofNat 32 4294967295) else none).bind (fun r => some (Const.bits .w32 r)) = _
  rw [if_pos hf]
  rfl

/-- The tail's test (`zext i8 → i32`, `== 0`) read back over the 256 bytes (Brownfield.SU.rd8, decided by the kernel). -/
theorem rd_z (x : BitVec 8) : decide (BitVec.setWidth 32 x = 0#32) = decide (x.toNat = 0) :=
  Brownfield.SU.rd8 (f := fun x => decide (BitVec.setWidth 32 x = 0#32)) (g := fun k => decide (k = 0)) (by decide +kernel) x

/-- The tail's branch taken (the byte is not zero): then the byte is not 0. -/
theorem zt_ne {b : Int} (hc : (!decide (BitVec.setWidth 32 (BitVec.ofInt 8 b) = 0#32)) = true) : b ≠ 0 := by
  intro h; subst h; revert hc; decide

/-- The tail's branch not taken: then the byte (in [0, 255]) is 0. -/
theorem zt_eq {b : Int} (h0 : 0 ≤ b) (h1 : b ≤ 255)
    (hc : (!decide (BitVec.setWidth 32 (BitVec.ofInt 8 b) = 0#32)) = false) : b = 0 := by
  rw [rd_z, toNat8 h0 h1] at hc
  simp at hc
  omega

/-- A `let` bound to a branch on a value, where each arm receives the branch's Boolean (StepW4's two rules; `ite_cases`'s twin). -/
theorem letIte_cases {P : Assn} {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest : Tm₂} {Q : Atom₂ → Assn} {c : Const} {β : Bool}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some β) (h₁ : β = true → Triple P (.letE τ e₁ rest) Q)
    (h₂ : β = false → Triple P (.letE τ e₂ rest) Q) : Triple P (.letE τ (.ite a e₁ e₂) rest) Q := by
  cases β with
  | true => exact letIte_true_rule ha hb (h₁ rfl)
  | false => exact letIte_false_rule ha hb (h₂ rfl)

/-- The label's cells as the loop copies them from p's next cell on: base's cells p + 1, …, p + k. -/
def dnCells (base p : Int) (fb : Int → Int) : Nat → List Int
  | 0 => []
  | k + 1 => fb (base + (p + 1)) :: dnCells base (p + 1) fb k

theorem dnCells_succ (base p : Int) (fb : Int → Int) (k : Nat) :
    dnCells base p fb (k + 1) = fb (base + (p + 1)) :: dnCells base (p + 1) fb k := rfl

/-- The cell block 23 stores: '.' (46) after a nonzero byte, 0 after a zero byte (`*++p ? '.' : 0`). -/
def dnTail (b : Int) : Int := if b ≠ 0 then 46 else 0

/-- One store at dest's next cell extends the written list by that cell (GreenUnescV1's `put_snoc`, over `dnPut`). -/
theorem dnPut_snoc (dest : Int) (w : List Int) (gd : Int → Int) (x : Int) {t : Int} (hw : (w.length : Int) = t) :
    dnPut dest (w ++ [x]) gd = Function.update (dnPut dest w gd) (dest + t) x := by
  funext a
  by_cases ha : a = dest + t
  · subst ha
    rw [Function.update_self]
    simp only [dnPut, List.length_append, List.length_singleton]
    rw [if_pos (by push_cast; omega)]
    have hk : (dest + t - dest).toNat = w.length := by omega
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [Function.update_of_ne ha]
    simp only [dnPut, List.length_append, List.length_singleton]
    by_cases h1 : dest ≤ a ∧ a < dest + w.length
    · have hk : (a - dest).toNat < w.length := by omega
      rw [if_pos (by push_cast; omega), if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hk]
    · rw [if_neg (by push_cast; omega), if_neg h1]

section
variable (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int)
  (s_space s_retval s_space_addr s_len s_i : BitVec 32) (s_end_addr s_src_addr s_dend : Int) (s_cond : BitVec 32)
  (s_end s_src : Int)

/-- Block 22 (`while.body`, `*dest++ = *++p`): strlcpy's block 3 under the map, the read at p + 1, no NUL test: base's probe at
  p, its cell p + 1 and the poison join, the byte's `ofInt 8`, dest's probe and the store at d, then block 21 with p + 1 and
  d + 1; in CPS. -/
theorem d22 (J : BitVec 32) (p d : Int) (g : Int → Int) (hp0 : 0 ≤ p) (hpL : p + 1 < (Lb : Int)) (hd0 : 0 ≤ d)
    (hdL : d < (Ld : Int)) (hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255)
    (H21 : ∀ g' : Int → Int, g' = Function.update g (dest + d) (fb (base + (p + 1))) →
      TDn base dest Lb Ld fb gd o 21 s_space s_retval s_space_addr s_len s_i J s_end_addr s_src_addr (p + 1) s_dend (d + 1) s_cond s_end s_src g') :
    TDn base dest Lb Ld fb gd o 22 s_space s_retval s_space_addr s_len s_i J s_end_addr s_src_addr p s_dend d s_cond s_end s_src g := by
  unfold TDn; refine goDn 22 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn (H21 _ (by
    show Function.update g (dest + d) ((BitVec.ofInt 8 (fb (base + (p + 1)))).toNat : Int) = _
    rw [toNat8 hb.1 hb.2, Int.toNat_of_nonneg hb.1])) rfl rfl

/-- Block 23 (`while.end`, `*dest++ = *++p ? '.' : 0`): block 22's read and store with the ternary between them (`zext`, `== 0`,
  two let-bound selects on one Boolean, `trunc`), then block 27 with p + 1 and d + 1; in CPS. -/
theorem d23 (J : BitVec 32) (p d : Int) (g : Int → Int) (hp0 : 0 ≤ p) (hpL : p + 1 < (Lb : Int)) (hd0 : 0 ≤ d)
    (hdL : d < (Ld : Int)) (hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255)
    (H27 : ∀ g' : Int → Int, g' = Function.update g (dest + d) (dnTail (fb (base + (p + 1)))) →
      TDn base dest Lb Ld fb gd o 27 s_space s_retval s_space_addr s_len s_i J s_end_addr s_src_addr (p + 1) s_dend (d + 1) s_cond s_end s_src g') :
    TDn base dest Lb Ld fb gd o 23 s_space s_retval s_space_addr s_len s_i J s_end_addr s_src_addr p s_dend d s_cond s_end s_src g := by
  unfold TDn; refine goDn 23 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine letIte_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hnz : fb (base + (p + 1)) ≠ 0 := zt_ne (b := fb (base + (p + 1))) hc
    vrunVJ FatDn_subst
    refine letIte_cases rfl rfl (fun hc' => ?_) (fun hc' => ?_)
    · vrunVJ FatDn_subst
      exact jDn (H27 _ (by rw [dnTail, if_pos hnz] <;> first | rfl | (congr 1; decide))) rfl rfl
    · exact absurd (hc.symm.trans hc') (by decide)
  · have hz : fb (base + (p + 1)) = 0 := zt_eq (b := fb (base + (p + 1))) hb.1 hb.2 hc
    vrunVJ FatDn_subst
    refine letIte_cases rfl rfl (fun hc' => ?_) (fun hc' => ?_)
    · exact absurd (hc.symm.trans hc') (by decide)
    · vrunVJ FatDn_subst
      exact jDn (H27 _ (by rw [dnTail, if_neg (fun h => h hz)] <;> first | rfl | (congr 1; decide))) rfl rfl

/-- ROW 844's LOOP: from block 21 (`while.cond`, `--j`) with k + 1 trips left (j = k + 1 < 2^31), p the label's read offset so far
  and dest holding `w` (d = its length), the loop copies base's cells p + 1, …, p + k (block 22, k times), then stores the tail
  of base's cell P = p + k + 1 (block 23), and reaches block 27 with p = P, d = D = d + k + 1 and dest holding
  W = w ++ those cells ++ [the tail]. By induction on k; j's checked decrement by hand (`decNsw32`). -/
theorem d21 (hbyte : Bytes base Lb fb) (P D : Int) (W : List Int) (hPL : P < (Lb : Int)) (hDL : D ≤ (Ld : Int))
    (H27 : ∀ (j : BitVec 32) (p' d' : Int) (g : Int → Int), p' = P → d' = D → g = dnPut dest W gd →
      TDn base dest Lb Ld fb gd o 27 s_space s_retval s_space_addr s_len s_i j s_end_addr s_src_addr p' s_dend d' s_cond s_end s_src g) :
    ∀ (k : Nat) (J : BitVec 32) (p d : Int) (w : List Int) (g : Int → Int),
      k + 1 = J.toNat → J.toNat < 2147483648 → p + k + 1 = P → d + k + 1 = D → (w.length : Int) = d → 0 ≤ p →
      w ++ dnCells base p fb k ++ [dnTail (fb (base + P))] = W → g = dnPut dest w gd →
      TDn base dest Lb Ld fb gd o 21 s_space s_retval s_space_addr s_len s_i J s_end_addr s_src_addr p s_dend d s_cond s_end s_src g := by
  intro k
  induction k with
  | zero =>
    intro J p d w g hk hJ hP hD hw hp0 hW hg
    have hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255 := hbyte (p + 1) (by omega) (by omega)
    unfold TDn; refine goDn 21 rfl rfl rfl ?_; vrunVJ FatDn_subst
    refine mopR (vs := [.const (.bits .w32 J), .const (.bits .w32 (BitVec.ofNat Width.w32.n 4294967295))])
      (c := .bits .w32 (J + 4294967295#32)) rfl
      (by rw [constsOf_two, Option.bind_some]; exact decNsw32 J (by omega) (by omega)) ?_
    vrunVJ FatDn_subst
    refine jDn (d23 base dest Lb Ld fb gd o s_space s_retval s_space_addr s_len s_i s_end_addr s_src_addr s_dend s_cond s_end s_src
      _ p d g hp0 (by omega) (by omega) (by omega) hb (fun g' hg' => H27 _ _ _ g' (by omega) (by omega) ?_)) rfl rfl
    rw [hg', hg, ← hW, show P = p + 1 by omega]
    simp only [dnCells, List.append_nil]
    exact (dnPut_snoc dest w gd _ hw).symm
  | succ k ih =>
    intro J p d w g hk hJ hP hD hw hp0 hW hg
    have hb : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255 := hbyte (p + 1) (by omega) (by omega)
    unfold TDn; refine goDn 21 rfl rfl rfl ?_; vrunVJ FatDn_subst
    refine mopR (vs := [.const (.bits .w32 J), .const (.bits .w32 (BitVec.ofNat Width.w32.n 4294967295))])
      (c := .bits .w32 (J + 4294967295#32)) rfl
      (by rw [constsOf_two, Option.bind_some]; exact decNsw32 J (by omega) (by omega)) ?_
    vrunVJ FatDn_subst
    refine jDn (d22 base dest Lb Ld fb gd o s_space s_retval s_space_addr s_len s_i s_end_addr s_src_addr s_dend s_cond s_end s_src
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

end Brownfield.DNV

#print axioms Brownfield.DNV.decNsw32
#print axioms Brownfield.DNV.rd_z
#print axioms Brownfield.DNV.zt_ne
#print axioms Brownfield.DNV.zt_eq
#print axioms Brownfield.DNV.letIte_cases
#print axioms Brownfield.DNV.dnPut_snoc
#print axioms Brownfield.DNV.d22
#print axioms Brownfield.DNV.d23
#print axioms Brownfield.DNV.d21
