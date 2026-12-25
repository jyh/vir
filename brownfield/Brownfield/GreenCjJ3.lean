/-
  row 1049 S3 (PREDICTIONS-CJSON-S3; DESIGN-CJSON-L2): the outer loop of cJSON_Minify v1.7.10 over T's hardened term, in STEP lemmas and with no induction, as GreenCjJ2 has the inner ones.
  - Part 1: the blocks of the outer loop one by one, over any cells g and any indices: nine tests, four steps over white space, two entries of comments, two stores, and the way back.
  - Part 2: the five ways through them, by putting the blocks together: no block is run again.
  - Part 3: what `mini` does at the top, in five equations; and the lemmas on lists, in GreenCjJ2's `At`.
  DECLARED (--void-ret): the term returns 0 where the C returns nothing.
-/
import Brownfield.GreenCjJ2

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (Md mini)

/-! ## 1. The blocks -/

theorem e9 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 9) ↔ v = 9 := rdS 9 (by decide +kernel) h.1 h.2
theorem e13 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 13) ↔ v = 13 := rdS 13 (by decide +kernel) h.1 h.2
theorem e32 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 32) ↔ v = 32 := rdS 32 (by decide +kernel) h.1 h.2

section
variable {p : Int} {L : Nat} {Q : Atom₂ → Assn} {w j : Int} {b1 b2 b3 b4 : Bool} {g : Int → Int}

/-- 4: is it a blank? -/
theorem c4 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (HY : g (p + j) = 32 → TC p L Q 5 w j b1 b2 b3 b4 g) (HN : g (p + j) ≠ 32 → TC p L Q 6 w j b1 b2 b3 b4 g) : TC p L Q 4 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 4 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e32 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e32 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 6: is it a tab? -/
theorem c6 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (HY : g (p + j) = 9 → TC p L Q 7 w j b1 b2 b3 b4 g) (HN : g (p + j) ≠ 9 → TC p L Q 8 w j b1 b2 b3 b4 g) : TC p L Q 6 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 6 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e9 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e9 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 8: is it a carriage return? -/
theorem c8 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (HY : g (p + j) = 13 → TC p L Q 9 w j b1 b2 b3 b4 g) (HN : g (p + j) ≠ 13 → TC p L Q 10 w j b1 b2 b3 b4 g) : TC p L Q 8 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 8 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e13 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e13 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 10: is it a newline? -/
theorem c10 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (HY : g (p + j) = 10 → TC p L Q 11 w j b1 b2 b3 b4 g) (HN : g (p + j) ≠ 10 → TC p L Q 12 w j b1 b2 b3 b4 g) : TC p L Q 10 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 10 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e10 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e10 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 12: is it a slash (the test for `//`)? -/
theorem c12 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (HY : g (p + j) = 47 → TC p L Q 13 w j b1 b2 b3 b4 g) (HN : g (p + j) ≠ 47 → TC p L Q 20 w j b1 b2 b3 b4 g) : TC p L Q 12 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 12 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e47 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e47 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 13: is the byte behind it a slash? -/
theorem c13 (hj0 : 0 ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (HY : g (p + (j + 1)) = 47 → TC p L Q 14 w j b1 b2 b3 b4 g) (HN : g (p + (j + 1)) ≠ 47 → TC p L Q 20 w j b1 b2 b3 b4 g) : TC p L Q 13 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 13 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e47 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e47 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 20: is it a slash (the test for a block comment)? -/
theorem c20 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (HY : g (p + j) = 47 → TC p L Q 21 w j b1 b2 b3 b4 g) (HN : g (p + j) ≠ 47 → TC p L Q 30 w j b1 b2 b3 b4 g) : TC p L Q 20 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 20 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e47 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e47 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 21: is the byte behind it a star? -/
theorem c21 (hj0 : 0 ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (HY : g (p + (j + 1)) = 42 → TC p L Q 22 w j b1 b2 b3 b4 g) (HN : g (p + (j + 1)) ≠ 42 → TC p L Q 30 w j b1 b2 b3 b4 g) : TC p L Q 21 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 21 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e42 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e42 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-- 30: is it a quote? -/
theorem c30 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (HY : g (p + j) = 34 → TC p L Q 31 w j b1 b2 b3 b4 g) (HN : g (p + j) ≠ 34 → TC p L Q 39 w j b1 b2 b3 b4 g) : TC p L Q 30 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 30 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e34 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e34 hb).2 h) (of_decide_eq_false hc)) rfl rfl

/-! The way back from each test's own exit. -/

theorem c46 (H : TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 46 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 46 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC H rfl rfl

theorem c45 (H : TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 45 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 45 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c46 H) rfl rfl

theorem c44 (H : TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 44 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 44 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c45 H) rfl rfl

theorem c43 (H : TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 43 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 43 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c44 H) rfl rfl

/-! White space is passed, by a block for each kind: 5, 7, 9, 11. -/

theorem c5 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (H : TC p L Q 3 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 5 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 5 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c46 H) rfl rfl

theorem c7 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (H : TC p L Q 3 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 7 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 7 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c45 H) rfl rfl

theorem c9 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (H : TC p L Q 3 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 9 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 9 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c44 H) rfl rfl

theorem c11 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (H : TC p L Q 3 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 11 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 11 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c43 H) rfl rfl

/-! The two comments are entered where they begin: 14, 22. -/

theorem c14 (H : TC p L Q 15 w j b1 b2 b3 b4 g) : TC p L Q 14 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 14 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC H rfl rfl

theorem c22 (H : TC p L Q 23 w j b1 b2 b3 b4 g) : TC p L Q 22 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 22 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC H rfl rfl

/-- 31: the opening quote is kept, and the string begins. -/
theorem c31 (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (H : TC p L Q 32 (w + 1) (j + 1) b1 b2 b3 b4 (Function.update g (p + w) (low (g (p + j))))) : TC p L Q 31 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 31 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC H rfl rfl

/-- 39, 40 to 46: any other byte is kept. -/
theorem c39 (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (H : TC p L Q 3 (w + 1) (j + 1) b1 b2 b3 b4 (Function.update g (p + w) (low (g (p + j))))) : TC p L Q 39 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 39 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c40 p L Q (w + 1) (j + 1) _ _ _ _ _ H) rfl rfl

/-! ## 2. The five ways -/

/-- White space: 3, 4, 5, 46, or by 6 and 7, 8 and 9, 10 and 11. -/
theorem whiteB (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (hc : g (p + j) = 32 ∨ g (p + j) = 9 ∨ g (p + j) = 13 ∨ g (p + j) = 10)
    (H : TC p L Q 3 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 3 w j b1 b2 b3 b4 g :=
  c3 p L Q w j b1 b2 b3 b4 g hj0 hjL hb
    (fun _ => c4 hj0 hjL hb (fun _ => c5 hj0 hjL H) fun h1 => c6 hj0 hjL hb (fun _ => c7 hj0 hjL H) fun h2 =>
      c8 hj0 hjL hb (fun _ => c9 hj0 hjL H) fun h3 => c10 hj0 hjL hb (fun _ => c11 hj0 hjL H) fun h4 => absurd hc (by omega))
    (fun h => absurd hc (by omega))

/-- 3, 4, 6, 8, 10: a byte that is neither a NUL nor white comes to the first test for a slash. -/
theorem inkB (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h0 : g (p + j) ≠ 0)
    (hc : ¬(g (p + j) = 32 ∨ g (p + j) = 9 ∨ g (p + j) = 13 ∨ g (p + j) = 10)) (H : TC p L Q 12 w j b1 b2 b3 b4 g) : TC p L Q 3 w j b1 b2 b3 b4 g :=
  c3 p L Q w j b1 b2 b3 b4 g hj0 hjL hb
    (fun _ => c4 hj0 hjL hb (fun h => absurd (Or.inl h) hc) fun _ => c6 hj0 hjL hb (fun h => absurd (Or.inr (Or.inl h)) hc) fun _ =>
      c8 hj0 hjL hb (fun h => absurd (Or.inr (Or.inr (Or.inl h))) hc) fun _ => c10 hj0 hjL hb (fun h => absurd (Or.inr (Or.inr (Or.inr h))) hc) fun _ => H)
    (fun h => absurd h h0)

/-- Two slashes: by 12, 13, 14 to the header of the `//` comment, with nothing passed. -/
theorem lineB (hj0 : 0 ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (hb' : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (h1 : g (p + j) = 47) (h2 : g (p + (j + 1)) = 47) (H : TC p L Q 15 w j b1 b2 b3 b4 g) : TC p L Q 3 w j b1 b2 b3 b4 g :=
  inkB hj0 (by omega) hb (by omega) (by omega) (c12 hj0 (by omega) hb (fun _ => c13 hj0 hjL hb' (fun _ => c14 H) fun h => absurd h2 h) fun h => absurd h1 h)

/-- A slash and a star: by 12, 13, 20, 21, 22 to the header of the block comment, with nothing passed. -/
theorem blockB (hj0 : 0 ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (hb' : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (h1 : g (p + j) = 47) (h2 : g (p + (j + 1)) = 42) (H : TC p L Q 23 w j b1 b2 b3 b4 g) : TC p L Q 3 w j b1 b2 b3 b4 g :=
  have h20 : TC p L Q 20 w j b1 b2 b3 b4 g := c20 hj0 (by omega) hb (fun _ => c21 hj0 hjL hb' (fun _ => c22 H) fun h => absurd h2 h) fun h => absurd h1 h
  inkB hj0 (by omega) hb (by omega) (by omega) (c12 hj0 (by omega) hb (fun _ => c13 hj0 hjL hb' (fun h => absurd h (by omega)) fun _ => h20) fun _ => h20)

/-- A quote: by 12, 20, 30, 31 into the string. -/
theorem quoteB (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h1 : g (p + j) = 34)
    (H : TC p L Q 32 (w + 1) (j + 1) b1 b2 b3 b4 (Function.update g (p + w) (low (g (p + j))))) : TC p L Q 3 w j b1 b2 b3 b4 g :=
  inkB hj0 hjL hb (by omega) (by omega) (c12 hj0 hjL hb (fun h => absurd h (by omega)) fun _ => c20 hj0 hjL hb (fun h => absurd h (by omega)) fun _ =>
    c30 hj0 hjL hb (fun _ => c31 hw0 hwL hj0 hjL hb H) fun h => absurd h1 h)

/-- Any other byte, a slash too if neither a slash nor a star is behind it: by 12, (13), 20, (21), 30, 39 to 46. -/
theorem plainB (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h0 : g (p + j) ≠ 0)
    (hc : ¬(g (p + j) = 32 ∨ g (p + j) = 9 ∨ g (p + j) = 13 ∨ g (p + j) = 10)) (h34 : g (p + j) ≠ 34)
    (hs : g (p + j) = 47 → j + 1 < (L : Int) ∧ (0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255) ∧ g (p + (j + 1)) ≠ 47 ∧ g (p + (j + 1)) ≠ 42)
    (H : TC p L Q 3 (w + 1) (j + 1) b1 b2 b3 b4 (Function.update g (p + w) (low (g (p + j))))) : TC p L Q 3 w j b1 b2 b3 b4 g :=
  have h30 : TC p L Q 30 w j b1 b2 b3 b4 g := c30 hj0 hjL hb (fun h => absurd h h34) fun _ => c39 hw0 hwL hj0 hjL hb H
  have h20 : TC p L Q 20 w j b1 b2 b3 b4 g := c20 hj0 hjL hb (fun h => c21 hj0 (hs h).1 (hs h).2.1 (fun h' => absurd h' (hs h).2.2.2) fun _ => h30) fun _ => h30
  inkB hj0 hjL hb h0 hc (c12 hj0 hjL hb (fun h => c13 hj0 (hs h).1 (hs h).2.1 (fun h' => absurd h' (hs h).2.2.1) fun _ => h20) fun _ => h20)

end

/-! ## 3. On lists -/

theorem mini_white {c : Nat} {t : List Nat} (h : c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10) : mini (c :: t) .top = mini t .top := by
  simp only [mini, if_pos h]

/-- `//`: the comment's own mode reads the two slashes and keeps nothing of them. -/
theorem mini_line {t : List Nat} : mini (47 :: 47 :: t) .top = mini (47 :: 47 :: t) .line := by simp [mini]

/-- A slash and a star: the same, and the star is searched too. -/
theorem mini_block {t : List Nat} : mini (47 :: 42 :: t) .top = mini (47 :: 42 :: t) .block := by simp [mini]

theorem mini_quote {t : List Nat} : mini (34 :: t) .top = (mini t .str).map (34 :: ·) := by simp [mini]

theorem mini_plain {c : Nat} {t : List Nat} (hw : ¬(c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10)) (h1 : ¬(c = 47 ∧ t.head? = some 47)) (h2 : ¬(c = 47 ∧ t.head? = some 42))
    (h34 : c ≠ 34) : mini (c :: t) .top = (mini t .top).map (c :: ·) := by
  simp only [mini, if_neg hw, if_neg h1, if_neg h2, if_neg h34]

/-- The end of the text: GreenCjJ's `top_nil`, in this form. -/
theorem top_end {p : Int} {s out : List Nat} : At p s out 3 .top [] := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain rfl : [] = r := Option.some.inj (show some [] = some r from hm)
  have e1 : s = pre := by simpa using hs
  have e2 : out = K := by simpa using ho
  subst e1; subst e2
  exact top_nil p _ _ b1 b2 b3 b4 hK

section
variable {p : Int} {s out : List Nat} (hT : Text s)
include hT

theorem top_white {c : Nat} {t : List Nat} (hc : c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10) (h : At p s out 3 .top t) : At p s out 3 .top (c :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨⟨hc1, hc2⟩, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  refine whiteB (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; omega) ?_
  have h2 := h (pre ++ [c]) K r b1 b2 b3 b4 (by rw [hs]; simp) (by simp; omega) (by rw [← mini_white hc]; exact hm) ho
  rwa [show (((pre ++ [c]).length : Nat) : Int) = (pre.length : Int) + 1 by simp] at h2

theorem top_line {t : List Nat} (h : At p s out 15 .line (47 :: 47 :: t)) : At p s out 3 .top (47 :: 47 :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  have hg1 := cell1 p hs hK
  simp only [List.length_cons] at hl
  exact lineB (by omega) (by omega) (by rw [hg]; omega) (by rw [hg1]; omega) (by rw [hg]; rfl) (by rw [hg1]; rfl)
    (h pre K r b1 b2 b3 b4 hs hK (by rw [← mini_line]; exact hm) ho)

theorem top_block {t : List Nat} (h : At p s out 23 .block (47 :: 42 :: t)) : At p s out 3 .top (47 :: 42 :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  have hg1 := cell1 p hs hK
  simp only [List.length_cons] at hl
  exact blockB (by omega) (by omega) (by rw [hg]; omega) (by rw [hg1]; omega) (by rw [hg]; rfl) (by rw [hg1]; rfl)
    (h pre K r b1 b2 b3 b4 hs hK (by rw [← mini_block]; exact hm) ho)

theorem top_quote {t : List Nat} (h : At p s out 32 .str t) : At p s out 3 .top (34 :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  rw [mini_quote] at hm
  obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact quoteB (by omega) (by omega) (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; rfl) (keep hT hs hK h hr ho b1 b2 b3 b4)

/-- The cell behind the read index: a byte of the text, or the NUL. -/
theorem next_cell {pre t K : List Nat} {c : Nat} (hs : s = pre ++ c :: t) (hK : K.length ≤ pre.length) :
    ∃ d : Nat, d ≤ 255 ∧ bufAt p (cur s K) (p + ((pre.length : Int) + 1)) = (d : Int) ∧ (d = 47 → t.head? = some 47) ∧ (d = 42 → t.head? = some 42) := by
  cases t with
  | nil => exact ⟨0, by omega, by have := cell p hs hK 1; simpa using this, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | cons d t => exact ⟨d, (hT d (by rw [hs]; simp)).2, cell1 p hs hK, fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

theorem top_plain {c : Nat} {t : List Nat} (hw : ¬(c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10)) (h1 : ¬(c = 47 ∧ t.head? = some 47)) (h2 : ¬(c = 47 ∧ t.head? = some 42))
    (h34 : c ≠ 34) (h : At p s out 3 .top t) : At p s out 3 .top (c :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨⟨hc1, hc2⟩, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  obtain ⟨d, hd, hgd, hd1, hd2⟩ := next_cell hT (p := p) hs hK
  rw [mini_plain hw h1 h2 h34] at hm
  obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp hm
  refine plainB (by omega) (by omega) (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; omega) (by rw [hg]; omega) (by rw [hg]; omega) (fun h47 => ?_)
    (keep hT hs hK h hr ho b1 b2 b3 b4)
  rw [hg] at h47
  have hc47 : c = 47 := by omega
  rw [hgd]
  exact ⟨by omega, by omega, fun h => h1 ⟨hc47, hd1 (by omega)⟩, fun h => h2 ⟨hc47, hd2 (by omega)⟩⟩

end

end Brownfield.CJV

#print axioms Brownfield.CJV.whiteB
#print axioms Brownfield.CJV.lineB
#print axioms Brownfield.CJV.blockB
#print axioms Brownfield.CJV.quoteB
#print axioms Brownfield.CJV.plainB
#print axioms Brownfield.CJV.top_end
#print axioms Brownfield.CJV.top_white
#print axioms Brownfield.CJV.top_line
#print axioms Brownfield.CJV.top_block
#print axioms Brownfield.CJV.top_quote
#print axioms Brownfield.CJV.top_plain
