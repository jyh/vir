/-
  row 1061 (PREDICTIONS-SUDO-P1-EXACT): WHAT THE LOOP OF CVE-2021-3156 WRITES, on every input. Lists only: no program is run here.
  `p1Out l k` is one pass over the cells l of `from` (row 1059's spec, tools/sudo_p1_domain.py): the text that sudo 1.9.5p1's loop writes when k arguments are asked for, or `none` where it reads behind the cells.
  Against row 704's words for the right text (`joinS`) and for the bug (`NoBug`: no argument ends in an unescaped backslash):
  - `join_clean`: where nothing hits the bug, the text is the right one, whatever lies behind the k arguments;
  - `exact_none`: where something hits it and `from` holds exactly the k arguments, it reads behind them: each hit eats a NUL, and k are asked for;
  - `wrong_text`: where something hits it and there is a text all the same, that text has a NUL in a cell where the right one has a backslash, and both go on behind it.
-/
import Brownfield.GreenUnescD6P1V

namespace Brownfield.SP1
open Brownfield.SU (unesc unesc_keep unesc_sp unesc_esc bsR bsR_succ bsR_end byt isSp)
open Brownfield.SD (NoZr Seg joinS)

/-! ## The spec -/

/-- The text that the loop writes, with k arguments still to read from the cells l. A NUL ends an argument and a space is written; a backslash with a byte behind it that is no space is dropped and THAT BYTE is
written, a NUL too; every other byte is written. -/
def p1Out : List Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | [], _ + 1 => none
  | [b], k + 1 => if b = 0 ∧ k = 0 then some [32] else none
  | b :: c :: r, k + 1 =>
    if b = 0 then (p1Out (c :: r) k).map (32 :: ·)
    else if b = 92 ∧ isSp c = false then (p1Out r (k + 1)).map (c :: ·)
    else (p1Out (c :: r) (k + 1)).map (b :: ·)
termination_by structural l => l

theorem p1Out_zero (l : List Nat) : p1Out l 0 = some [] := by
  cases l with
  | nil => rfl
  | cons b l => cases l <;> rfl

theorem p1Out_nil (k : Nat) : p1Out [] (k + 1) = none := rfl

/-- The end of an argument. -/
theorem p1Out_nul (l : List Nat) (k : Nat) : p1Out (0 :: l) (k + 1) = (p1Out l k).map (32 :: ·) := by
  cases l with
  | nil => cases k <;> simp [p1Out]
  | cons c r => simp [p1Out]

/-- A byte that is kept. -/
theorem p1Out_keep {b : Nat} (h0 : b ≠ 0) (h : b ≠ 92) (l : List Nat) (k : Nat) : p1Out (b :: l) (k + 1) = (p1Out l (k + 1)).map (b :: ·) := by
  cases l with
  | nil => simp [p1Out, h0]
  | cons c r => simp [p1Out, h0, h]

/-- A backslash in the last cell: the loop looks at the cell behind it. -/
theorem p1Out_bs_end (k : Nat) : p1Out [92] (k + 1) = none := by simp [p1Out]

/-- A backslash before a space is kept. -/
theorem p1Out_sp {c : Nat} (hc : isSp c = true) (r : List Nat) (k : Nat) : p1Out (92 :: c :: r) (k + 1) = (p1Out (c :: r) (k + 1)).map (92 :: ·) := by
  simp [p1Out, hc]

/-- A backslash before any other byte, A NUL TOO: that byte is written, and the loop goes on behind it in the same argument. -/
theorem p1Out_esc {c : Nat} (hc : isSp c = false) (r : List Nat) (k : Nat) : p1Out (92 :: c :: r) (k + 1) = (p1Out r (k + 1)).map (c :: ·) := by
  simp [p1Out, hc]

theorem map_some {f : List Nat → List Nat} {o : Option (List Nat)} {S : List Nat} (h : o.map f = some S) : ∃ s, o = some s ∧ S = f s := by
  obtain ⟨s, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨s, h1, h2.symm⟩

theorem cnt_cons (b : Nat) (l : List Nat) : l.count 0 ≤ (b :: l).count 0 := by
  rw [List.count_cons]; exact Nat.le_add_right _ _

/-- A text for k arguments has read k NULs that are no escaped ones, and holds k spaces for them. -/
theorem p1Out_count : ∀ (l : List Nat) (k : Nat) (S : List Nat), p1Out l k = some S → k ≤ l.count 0 ∧ k ≤ S.length
  | _, 0, _, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | [], k + 1, _, h => by simp [p1Out] at h
  | [b], k + 1, S, h => by
    simp only [p1Out] at h
    split at h
    · next hb =>
      obtain ⟨rfl, rfl⟩ := hb
      obtain rfl := Option.some.inj h
      exact ⟨by simp, by simp⟩
    · simp at h
  | b :: c :: r, k + 1, S, h => by
    by_cases h0 : b = 0
    · subst h0
      rw [p1Out_nul] at h
      obtain ⟨s, h', rfl⟩ := map_some h
      have i := p1Out_count (c :: r) k s h'
      rw [List.count_cons_self, List.length_cons]
      omega
    · by_cases h9 : b = 92
      · subst h9
        have j := cnt_cons 92 (c :: r)
        cases hs : isSp c with
        | true =>
          rw [p1Out_sp hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          have i := p1Out_count (c :: r) (k + 1) s h'
          rw [List.length_cons]
          omega
        | false =>
          rw [p1Out_esc hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          have i := p1Out_count r (k + 1) s h'
          have j' := cnt_cons c r
          rw [List.length_cons]
          omega
      · have j := cnt_cons b (c :: r)
        rw [p1Out_keep h0 h9] at h
        obtain ⟨s, h', rfl⟩ := map_some h
        have i := p1Out_count (c :: r) (k + 1) s h'
        rw [List.length_cons]
        omega

/-! ## One argument -/

/-- An argument that does not hit the bug: its unescape and a space, and the rest with one argument less. -/
theorem arg_clean : ∀ (a : List Nat), (∀ b ∈ a, b ≠ 0) → hitsBug a = false → ∀ (r : List Nat) (k : Nat),
    p1Out (a ++ 0 :: r) (k + 1) = (p1Out r k).map (fun s => unesc a ++ 32 :: s)
  | [], _, _, r, k => p1Out_nul r k
  | [b], h0, hh, r, k => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    have hb : b ≠ 92 := by rintro rfl; exact absurd hh (by decide)
    show p1Out (b :: 0 :: r) (k + 1) = _
    rw [p1Out_keep hb0 hb, p1Out_nul, Option.map_map]
    first | done | rfl
  | b :: c :: a, h0, hh, r, k => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    by_cases hb : b = 92
    · subst hb
      cases hs : isSp c with
      | true =>
        rw [hitsBug_sp hs] at hh
        have ih := arg_clean (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh r k
        show p1Out (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Out_sp hs, show c :: (a ++ 0 :: r) = (c :: a) ++ 0 :: r from rfl, ih, Option.map_map, unesc_sp hs]
        first | done | rfl
      | false =>
        rw [hitsBug_esc hs] at hh
        have ih := arg_clean a (fun x hx => h0 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hh r k
        show p1Out (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Out_esc hs, ih, Option.map_map, unesc_esc hs]
        first | done | rfl
    · rw [hitsBug_keep hb] at hh
      have ih := arg_clean (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh r k
      show p1Out (b :: ((c :: a) ++ 0 :: r)) (k + 1) = _
      rw [p1Out_keep hb0 hb, ih, Option.map_map, unesc_keep hb]
      first | done | rfl

/-- An argument that hits the bug: where its unescape ends in the backslash, the loop writes the NUL, and it goes on in the rest WITH AS MANY ARGUMENTS TO READ AS BEFORE. -/
theorem arg_hit : ∀ (a : List Nat), (∀ b ∈ a, b ≠ 0) → hitsBug a = true → ∃ u, unesc a = u ++ [92] ∧
    ∀ (r : List Nat) (k : Nat), p1Out (a ++ 0 :: r) (k + 1) = (p1Out r (k + 1)).map (fun s => u ++ 0 :: s)
  | [], _, hh => absurd hh (by decide)
  | [b], _, hh => by
    have hb : b = 92 := by simpa [hitsBug] using hh
    subst hb
    refine ⟨[], rfl, fun r k => ?_⟩
    show p1Out (92 :: 0 :: r) (k + 1) = _
    rw [p1Out_esc (by decide)]
    first | done | rfl
  | b :: c :: a, h0, hh => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    by_cases hb : b = 92
    · subst hb
      cases hs : isSp c with
      | true =>
        rw [hitsBug_sp hs] at hh
        obtain ⟨u, hu, ih⟩ := arg_hit (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh
        refine ⟨92 :: u, by rw [unesc_sp hs, hu, List.cons_append], fun r k => ?_⟩
        show p1Out (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Out_sp hs, show c :: (a ++ 0 :: r) = (c :: a) ++ 0 :: r from rfl, ih, Option.map_map]
        first | done | rfl
      | false =>
        rw [hitsBug_esc hs] at hh
        obtain ⟨u, hu, ih⟩ := arg_hit a (fun x hx => h0 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hh
        refine ⟨c :: u, by rw [unesc_esc hs, hu, List.cons_append], fun r k => ?_⟩
        show p1Out (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Out_esc hs, ih, Option.map_map]
        first | done | rfl
    · rw [hitsBug_keep hb] at hh
      obtain ⟨u, hu, ih⟩ := arg_hit (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh
      refine ⟨b :: u, by rw [unesc_keep hb, hu, List.cons_append], fun r k => ?_⟩
      show p1Out (b :: ((c :: a) ++ 0 :: r)) (k + 1) = _
      rw [p1Out_keep hb0 hb, ih, Option.map_map]
      first | done | rfl

/-! ## The cells of `from`, cut at an argument's end -/

theorem byt_zero {fr : Int} {ff : Int → Int} {o : Int} : byt fr ff o = 0 ↔ BitVec.ofInt 8 (ff (fr + o)) = 0 := by
  constructor
  · intro h
    exact BitVec.eq_of_toNat_eq h
  · intro h
    unfold byt
    rw [h]
    first | done | rfl

theorem bsR_split (fr : Int) (ff : Int → Int) (L z : Int) : ∀ (m : Nat) (o : Int), m = (z - o).toNat → o ≤ z → z ≤ L →
    bsR fr ff L o = bsR fr ff z o ++ bsR fr ff L z
  | 0, o, hm, h1, _ => by
    have e : o = z := by omega
    rw [e, bsR_end, List.nil_append]
  | m + 1, o, hm, _, h2 => by
    rw [bsR_succ fr ff L o (by omega), bsR_succ fr ff z o (by omega), bsR_split fr ff L z m (o + 1) (by omega) (by omega) h2, List.cons_append]

theorem bsR_cut {fr : Int} {ff : Int → Int} {o z L : Int} (hoz : o ≤ z) (hzL : z < L) (hz0 : BitVec.ofInt 8 (ff (fr + z)) = 0) :
    bsR fr ff L o = bsR fr ff z o ++ 0 :: bsR fr ff L (z + 1) := by
  rw [bsR_split fr ff L z _ o rfl hoz (by omega), bsR_succ fr ff L z hzL, byt_zero.2 hz0]

theorem mem_bsR (fr : Int) (ff : Int → Int) (z : Int) : ∀ (m : Nat) (o : Int), m = (z - o).toNat → NoZr fr ff o z → ∀ b ∈ bsR fr ff z o, b ≠ 0
  | 0, o, hm, _, b, hb => by
    have he : bsR fr ff z o = [] := by unfold bsR; rw [← hm]; rfl
    rw [he] at hb
    simp at hb
  | m + 1, o, hm, hn, b, hb => by
    rw [bsR_succ fr ff z o (by omega)] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact fun h => hn o (Int.le_refl o) (by omega) (byt_zero.1 h)
    · exact mem_bsR fr ff z m (o + 1) (by omega) (by intro j h1 h2; exact hn j (by omega) h2) b hb

/-! ## The k arguments -/

/-- Where the last argument's NUL has been read: k arguments from o fill `from` exactly if this is its length. -/
def endOf : Int → List Int → Int
  | o, [] => o
  | _, z :: zs => endOf (z + 1) zs

/-- **No hit: the right text,** whatever lies behind the k arguments. -/
theorem join_clean (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (zs : List Int) (o : Int), Seg fr Lf ff o zs → NoBug fr ff o zs →
    p1Out (bsR fr ff Lf o) zs.length = some (joinS fr ff o zs)
  | [], _, _, _ => p1Out_zero _
  | z :: zs, o, hs, hn => by
    obtain ⟨hoz, hzL, hz0, hnz, hrest⟩ := hs
    obtain ⟨hb, hn'⟩ := hn
    show p1Out (bsR fr ff Lf o) (zs.length + 1) = _
    rw [bsR_cut hoz hzL hz0, arg_clean _ (mem_bsR fr ff z _ o rfl hnz) hb, join_clean fr Lf ff zs (z + 1) hrest hn']
    first | done | rfl

/-- Exactly k arguments hold exactly k NULs. -/
theorem cnt_exact (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (zs : List Int) (o : Int), Seg fr Lf ff o zs → endOf o zs = (Lf : Int) →
    (bsR fr ff Lf o).count 0 = zs.length
  | [], o, _, he => by
    have he' : o = (Lf : Int) := he
    rw [he', bsR_end]
    first | done | rfl
  | z :: zs, o, hs, he => by
    obtain ⟨hoz, hzL, hz0, hnz, hrest⟩ := hs
    have hm : (0 : Nat) ∉ bsR fr ff z o := fun h => mem_bsR fr ff z _ o rfl hnz 0 h rfl
    rw [bsR_cut hoz hzL hz0, List.count_append, List.count_cons_self, cnt_exact fr Lf ff zs (z + 1) hrest he, List.count_eq_zero_of_not_mem hm, List.length_cons]
    first | done | omega

/-- **A hit, and exactly k arguments: the loop reads behind them.** -/
theorem exact_none (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (zs : List Int) (o : Int), Seg fr Lf ff o zs → endOf o zs = (Lf : Int) → ¬ NoBug fr ff o zs →
    p1Out (bsR fr ff Lf o) zs.length = none
  | [], _, _, _, hn => absurd True.intro hn
  | z :: zs, o, hs, he, hn => by
    obtain ⟨hoz, hzL, hz0, hnz, hrest⟩ := hs
    show p1Out (bsR fr ff Lf o) (zs.length + 1) = none
    rw [bsR_cut hoz hzL hz0]
    cases hb : hitsBug (bsR fr ff z o) with
    | true =>
      obtain ⟨u, -, h⟩ := arg_hit _ (mem_bsR fr ff z _ o rfl hnz) hb
      rw [h]
      cases hp : p1Out (bsR fr ff Lf (z + 1)) (zs.length + 1) with
      | none => rfl
      | some S =>
        have i := (p1Out_count _ _ _ hp).1
        rw [cnt_exact fr Lf ff zs (z + 1) hrest he] at i
        omega
    | false =>
      rw [arg_clean _ (mem_bsR fr ff z _ o rfl hnz) hb, exact_none fr Lf ff zs (z + 1) hrest he (fun h => hn ⟨hb, h⟩)]
      first | done | rfl

/-- **A hit, and a text all the same: it is never the right one.** The two agree up to a cell where the loop has written the escaped NUL and the right text has the backslash, and both go on behind it. -/
theorem wrong_text (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (zs : List Int) (o : Int) (S1 : List Nat), Seg fr Lf ff o zs → ¬ NoBug fr ff o zs →
    p1Out (bsR fr ff Lf o) zs.length = some S1 → ∃ u x y, S1 = u ++ 0 :: x ∧ joinS fr ff o zs = u ++ 92 :: y ∧ x ≠ [] ∧ y ≠ []
  | [], _, _, _, hn, _ => absurd True.intro hn
  | z :: zs, o, S1, hs, hn, hp => by
    obtain ⟨hoz, hzL, hz0, hnz, hrest⟩ := hs
    have hp' : p1Out (bsR fr ff Lf o) (zs.length + 1) = some S1 := hp
    rw [bsR_cut hoz hzL hz0] at hp'
    cases hb : hitsBug (bsR fr ff z o) with
    | true =>
      obtain ⟨u, hu, h⟩ := arg_hit _ (mem_bsR fr ff z _ o rfl hnz) hb
      rw [h] at hp'
      obtain ⟨s, hs', rfl⟩ := map_some hp'
      refine ⟨u, s, 32 :: joinS fr ff (z + 1) zs, rfl, ?_, ?_, List.cons_ne_nil _ _⟩
      · show unesc (bsR fr ff z o) ++ (32 :: joinS fr ff (z + 1) zs) = _
        rw [hu, List.append_assoc, List.singleton_append]
      · rintro rfl
        have i := (p1Out_count _ _ _ hs').2
        simp at i
    | false =>
      rw [arg_clean _ (mem_bsR fr ff z _ o rfl hnz) hb] at hp'
      obtain ⟨s, hs', rfl⟩ := map_some hp'
      obtain ⟨u, x, y, rfl, h2, hx, hy⟩ := wrong_text fr Lf ff zs (z + 1) s hrest (fun h => hn ⟨hb, h⟩) hs'
      refine ⟨unesc (bsR fr ff z o) ++ 32 :: u, x, y, ?_, ?_, hx, hy⟩
      · simp
      · show unesc (bsR fr ff z o) ++ (32 :: joinS fr ff (z + 1) zs) = _
        rw [h2]
        simp

/-! ## At RefuteUnescD6's inputs -/

example : p1Out [92, 0, 120, 0] 2 = none := by decide
example : p1Out [92, 0, 120, 0, 65, 65, 65, 65, 0] 2 = some [0, 120, 32, 65, 65, 65, 65, 32] := by decide
example : p1Out [97, 0, 98, 0] 2 = some [97, 32, 98, 32] := by decide

end Brownfield.SP1

#print axioms Brownfield.SP1.p1Out
#print axioms Brownfield.SP1.join_clean
#print axioms Brownfield.SP1.exact_none
#print axioms Brownfield.SP1.wrong_text
