/-
  row 1071 (PREDICTIONS-SUDO-P2-EXACT): WHAT THE FIXED LOOP OF sudo 1.9.5p2 WRITES, on every input. Lists only: no program is run here.
  `p2Out l k` is one pass over the cells l of `from` with k arguments to read (row 1066's spec, tools/sudo_p2_domain.py): the bytes that the loop would write with room without end, and whether it comes to the end of the k arguments. It differs from the old
  loop's `p1Out` in one thing: a backslash before a NUL is KEPT, so no NUL is ever passed over.
  - `p2Out_done`: it comes to their end if and only if there are at least k NULs;
  - `join_text`: where the arguments are there, the bytes are the right text, `joinS`, whatever lies behind them, and whether or not one of them ends in a backslash;
  - `joinS_length`: that text is no longer than the arguments with one byte more for each, the size that sudo's caller computes.
-/
import Brownfield.SudoP1Spec

namespace Brownfield.SP2
open Brownfield.SU (unesc unesc_keep unesc_sp unesc_esc bsN bsR bsR_succ bsR_end byt isSp)
open Brownfield.SD (NoZr Seg joinS)
open Brownfield.SP1 (byt_zero bsR_cut mem_bsR endOf)

/-! ## The spec -/

/-- One byte more in front. -/
def out1 (b : Nat) (p : List Nat × Bool) : List Nat × Bool := (b :: p.1, p.2)

theorem out1_eq {b : Nat} {p : List Nat × Bool} {R : List Nat} {dn : Bool} (h : out1 b p = (R, dn)) : ∃ R', p = (R', dn) ∧ R = b :: R' := by
  obtain ⟨q, d⟩ := p
  have h1 : b :: q = R := congrArg Prod.fst h
  have h2 : d = dn := congrArg Prod.snd h
  subst h1 h2
  exact ⟨q, rfl, rfl⟩

/-- (What the loop writes with k arguments still to read from the cells l, whether it comes to their end.) A NUL ends an argument and a space is written; a backslash with a byte behind it that is neither a NUL nor a space is dropped and that byte is
written; every other byte is written. A backslash in the last cell writes nothing: the loop looks behind it first. -/
def p2Out : List Nat → Nat → List Nat × Bool
  | _, 0 => ([], true)
  | [], _ + 1 => ([], false)
  | [b], k + 1 => if b = 0 then ([32], decide (k = 0)) else if b = 92 then ([], false) else ([b], false)
  | b :: c :: r, k + 1 =>
    if b = 0 then out1 32 (p2Out (c :: r) k)
    else if b = 92 ∧ c ≠ 0 ∧ isSp c = false then out1 c (p2Out r (k + 1))
    else out1 b (p2Out (c :: r) (k + 1))
termination_by structural l => l

theorem p2Out_zero (l : List Nat) : p2Out l 0 = ([], true) := by
  cases l with
  | nil => rfl
  | cons b l => cases l <;> rfl

theorem p2Out_nil (k : Nat) : p2Out [] (k + 1) = ([], false) := rfl

/-- The end of an argument. -/
theorem p2Out_nul (l : List Nat) (k : Nat) : p2Out (0 :: l) (k + 1) = out1 32 (p2Out l k) := by
  cases l with
  | nil => cases k <;> simp [p2Out, out1]
  | cons c r => simp [p2Out]

/-- A byte that is kept. -/
theorem p2Out_keep {b : Nat} (h0 : b ≠ 0) (h : b ≠ 92) (l : List Nat) (k : Nat) : p2Out (b :: l) (k + 1) = out1 b (p2Out l (k + 1)) := by
  cases l with
  | nil => simp [p2Out, out1, h0, h]
  | cons c r => simp [p2Out, h0, h]

/-- A backslash in the last cell: the loop looks at the cell behind it, and has written nothing. -/
theorem p2Out_bs_end (k : Nat) : p2Out [92] (k + 1) = ([], false) := by simp [p2Out]

/-- **The fix:** a backslash before a NUL is written, and the NUL is still there to end the argument. -/
theorem p2Out_bs_nul {c : Nat} (hc : c = 0) (r : List Nat) (k : Nat) : p2Out (92 :: c :: r) (k + 1) = out1 92 (p2Out (c :: r) (k + 1)) := by
  subst hc
  simp [p2Out]

/-- A backslash before a space is kept. -/
theorem p2Out_sp {c : Nat} (hc : isSp c = true) (r : List Nat) (k : Nat) : p2Out (92 :: c :: r) (k + 1) = out1 92 (p2Out (c :: r) (k + 1)) := by
  simp [p2Out, hc]

/-- A backslash before any other byte: that byte is written. -/
theorem p2Out_esc {c : Nat} (h0 : c ≠ 0) (hc : isSp c = false) (r : List Nat) (k : Nat) : p2Out (92 :: c :: r) (k + 1) = out1 c (p2Out r (k + 1)) := by
  simp [p2Out, h0, hc]

theorem cnt_ne {b : Nat} (h : b ≠ 0) (l : List Nat) : (b :: l).count 0 = l.count 0 := by
  rw [List.count_cons]
  simp [h]

/-- **It comes to the end of the k arguments if and only if there are at least k NULs.** -/
theorem p2Out_done : ∀ (l : List Nat) (k : Nat), (p2Out l k).2 = true ↔ k ≤ l.count 0
  | l, 0 => by rw [p2Out_zero]; simp
  | [], k + 1 => by rw [p2Out_nil]; simp
  | [b], k + 1 => by
    by_cases h0 : b = 0
    · subst h0
      cases k <;> simp [p2Out]
    · by_cases h9 : b = 92
      · subst h9
        rw [p2Out_bs_end]; simp
      · rw [p2Out_keep h0 h9, p2Out_nil, cnt_ne h0]; simp [out1]
  | b :: c :: r, k + 1 => by
    have i0 := p2Out_done (c :: r) k
    have i1 := p2Out_done (c :: r) (k + 1)
    have i2 := p2Out_done r (k + 1)
    by_cases h0 : b = 0
    · subst h0
      rw [p2Out_nul, List.count_cons_self]
      exact i0.trans (by omega)
    · rw [cnt_ne h0]
      by_cases h9 : b = 92
      · subst h9
        by_cases hz : c = 0
        · rw [p2Out_bs_nul hz]
          exact i1
        · cases hs : isSp c with
          | true => rw [p2Out_sp hs]; exact i1
          | false => rw [p2Out_esc hz hs, cnt_ne hz]; exact i2
      · rw [p2Out_keep h0 h9]
        exact i1

/-! ## The k arguments -/

/-- An argument: its unescape and a space, and the rest with one argument less. Nothing is asked of a backslash at its end. -/
theorem arg_text : ∀ (a : List Nat), (∀ b ∈ a, b ≠ 0) → ∀ (r : List Nat) (k : Nat),
    p2Out (a ++ 0 :: r) (k + 1) = (unesc a ++ 32 :: (p2Out r k).1, (p2Out r k).2)
  | [], _, r, k => p2Out_nul r k
  | [b], h0, r, k => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    show p2Out (b :: 0 :: r) (k + 1) = _
    by_cases hb : b = 92
    · subst hb
      rw [p2Out_bs_nul rfl, p2Out_nul]
      first | done | rfl
    · rw [p2Out_keep hb0 hb, p2Out_nul]
      first | done | rfl
  | b :: c :: a, h0, r, k => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    have hc0 : c ≠ 0 := h0 c (by simp)
    have i1 := arg_text (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) r k
    have i2 := arg_text a (fun x hx => h0 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) r k
    rw [List.cons_append] at i1
    show p2Out (b :: c :: (a ++ 0 :: r)) (k + 1) = _
    by_cases hb : b = 92
    · subst hb
      cases hs : isSp c with
      | true =>
        rw [p2Out_sp hs, i1, unesc_sp hs]
        first | done | rfl
      | false =>
        rw [p2Out_esc hc0 hs, i2, unesc_esc hs]
        first | done | rfl
    · rw [p2Out_keep hb0 hb, i1, unesc_keep hb]
      first | done | rfl

/-- **Where the k arguments are there, the text is the right one,** and it comes to their end. -/
theorem join_text (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (zs : List Int) (o : Int), Seg fr Lf ff o zs →
    p2Out (bsR fr ff Lf o) zs.length = (joinS fr ff o zs, true)
  | [], _, _ => p2Out_zero _
  | z :: zs, o, hs => by
    obtain ⟨hoz, hzL, hz0, hnz, hrest⟩ := hs
    show p2Out (bsR fr ff Lf o) (zs.length + 1) = _
    rw [bsR_cut hoz hzL hz0, arg_text _ (mem_bsR fr ff z _ o rfl hnz), join_text fr Lf ff zs (z + 1) hrest]
    first | done | rfl

theorem unesc_length : ∀ (l : List Nat), (unesc l).length ≤ l.length
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | b :: c :: r => by
    have i1 := unesc_length (c :: r)
    have i2 := unesc_length r
    simp only [List.length_cons] at i1 ⊢
    by_cases hb : b = 92
    · subst hb
      cases hs : isSp c with
      | true => rw [unesc_sp hs, List.length_cons]; omega
      | false => rw [unesc_esc hs, List.length_cons]; omega
    · rw [unesc_keep hb, List.length_cons]; omega

theorem bsN_length (fr : Int) (ff : Int → Int) : ∀ (n : Nat) (o : Int), (bsN fr ff n o).length = n
  | 0, _ => rfl
  | n + 1, o => by
    show (byt fr ff o :: bsN fr ff n (o + 1)).length = n + 1
    rw [List.length_cons, bsN_length fr ff n]

/-- **The right text is no longer than the k arguments,** their NULs counted. -/
theorem joinS_length (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (zs : List Int) (o : Int), Seg fr Lf ff o zs →
    ((joinS fr ff o zs).length : Int) ≤ endOf o zs - o
  | [], o, _ => by
    show ((0 : Nat) : Int) ≤ o - o
    omega
  | z :: zs, o, hs => by
    obtain ⟨hoz, -, -, -, hrest⟩ := hs
    have i := joinS_length fr Lf ff zs (z + 1) hrest
    have j := unesc_length (bsR fr ff z o)
    have e : (bsR fr ff z o).length = (z - o).toNat := bsN_length fr ff _ o
    show ((unesc (bsR fr ff z o) ++ (32 :: joinS fr ff (z + 1) zs)).length : Int) ≤ endOf (z + 1) zs - o
    rw [List.length_append, List.length_cons]
    omega

/-! ## k NULs are k arguments (from the read of rows 1061 to 1065, attempts/Read1062Probe.lean) -/

theorem first_zero (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (m : Nat) (o : Int), m = ((Lf : Int) - o).toNat → 0 < (bsR fr ff Lf o).count 0 →
    ∃ z, o ≤ z ∧ z < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + z)) = 0 ∧ NoZr fr ff o z
  | 0, o, hm, h => by
    have he : bsR fr ff Lf o = [] := by unfold bsR; rw [← hm]; rfl
    rw [he] at h
    simp at h
  | m + 1, o, hm, h => by
    by_cases h0 : byt fr ff o = 0
    · exact ⟨o, Int.le_refl o, by omega, byt_zero.1 h0, fun j h1 h2 => by omega⟩
    · rw [bsR_succ fr ff Lf o (by omega), List.count_cons_of_ne h0] at h
      obtain ⟨z, h1, h2, h3, h4⟩ := first_zero fr Lf ff m (o + 1) (by omega) h
      refine ⟨z, by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      rcases Int.lt_or_eq_of_le hj1 with hj | hj
      · exact h4 j (by omega) hj2
      · subst hj
        exact fun hc => h0 (byt_zero.2 hc)

/-- At least k NULs from o on: the ends of k arguments. -/
theorem seg_of_count (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (k : Nat) (o : Int), k ≤ (bsR fr ff Lf o).count 0 → ∃ zs, zs.length = k ∧ Seg fr Lf ff o zs
  | 0, _, _ => ⟨[], rfl, trivial⟩
  | k + 1, o, h => by
    obtain ⟨z, h1, h2, h3, h4⟩ := first_zero fr Lf ff _ o rfl (by omega)
    have hm : (0 : Nat) ∉ bsR fr ff z o := fun h => mem_bsR fr ff z _ o rfl h4 0 h rfl
    rw [bsR_cut h1 h2 h3, List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hm] at h
    obtain ⟨zs, hl, hs⟩ := seg_of_count fr Lf ff k (z + 1) (by omega)
    exact ⟨z :: zs, by rw [List.length_cons, hl], h1, h2, h3, h4, hs⟩

/-! ## At RefuteUnescD6's inputs -/

example : p2Out [92, 0, 120, 0] 2 = ([92, 32, 120, 32], true) := by decide
example : p2Out [92, 0, 120, 0, 65, 65, 65, 65, 0] 2 = ([92, 32, 120, 32], true) := by decide
example : p2Out [92, 0, 120, 0] 3 = ([92, 32, 120, 32], false) := by decide
example : p2Out [97, 92] 1 = ([97], false) := by decide

end Brownfield.SP2

#print axioms Brownfield.SP2.p2Out
#print axioms Brownfield.SP2.p2Out_done
#print axioms Brownfield.SP2.join_text
#print axioms Brownfield.SP2.joinS_length
#print axioms Brownfield.SP2.seg_of_count
