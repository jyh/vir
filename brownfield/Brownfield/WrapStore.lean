/-
  Rows 1000 and 1001 (PREDICTIONS-WRAPPER): the stores that the wrapper's theorem gives the compiled program. GENERIC: names no program.
  - `fillF h p f n`: n cells from p, cell a holding f a, inserted into h (`Store.fill` with a function in place of one value);
  - `regSt p n f`: the store that owns exactly the region at p of n cells with contents f; `regSt_at`: it is `RegionAt p n f`;
  - `regSt_disj`: two of them whose bases differ and whose intervals do not meet are disjoint;
  - for the union of three, `st3`: its region and cell lookups case by case, and `st3_wf`, `st3_placed`, `st3_cells`.
-/
import VIRL2.Axioms
import Brownfield.S2B.LoaderB

namespace Brownfield.WS
open VIRL1 VIRL2 VIRC Brownfield.LoaderB

/-- n cells from p, cell a holding f a, inserted into h. -/
def fillF (h : Finmap (fun _ : Int => Int)) (p : Int) (f : Int → Int) : Nat → Finmap (fun _ : Int => Int)
  | 0 => h
  | k + 1 => (fillF h p f k).insert (p + k) (f (p + k))

theorem lookup_fillF (h : Finmap (fun _ : Int => Int)) (p : Int) (f : Int → Int) :
    ∀ (k : Nat) (a : Int), (fillF h p f k).lookup a = if p ≤ a ∧ a < p + k then some (f a) else h.lookup a
  | 0, a => by
    simp only [fillF]
    split_ifs with hc
    · omega
    · rfl
  | k + 1, a => by
    rw [fillF]
    by_cases ha : a = p + k
    · subst ha; rw [Finmap.lookup_insert]; split_ifs with hc
      · rfl
      · push_cast at hc; omega
    · rw [Finmap.lookup_insert_of_ne _ ha, lookup_fillF h p f k a]
      split_ifs with h₁ h₂ h₂ <;> first | rfl | (push_cast at *; omega)

/-- The store that owns exactly the region at p of n cells, cell a holding f a. -/
def regSt (p : Int) (n : Nat) (f : Int → Int) : Store := ⟨fillF ∅ p f n, Finmap.singleton p n⟩

theorem regSt_H (p : Int) (n : Nat) (f : Int → Int) (a : Int) :
    (regSt p n f).H.lookup a = if Store.InRegion a p n then some (f a) else none := by
  show (fillF ∅ p f n).lookup a = _
  rw [lookup_fillF]
  by_cases hc : p ≤ a ∧ a < p + n
  · rw [if_pos hc, if_pos (show Store.InRegion a p n from hc)]
  · rw [if_neg hc, if_neg (show ¬ Store.InRegion a p n from hc)]; rfl

theorem regSt_at (p : Int) (n : Nat) (f : Int → Int) : RegionAt p n f (regSt p n f) := ⟨rfl, regSt_H p n f⟩

theorem mem_regSt_H (p : Int) (n : Nat) (f : Int → Int) (a : Int) : a ∈ (regSt p n f).H ↔ Store.InRegion a p n := by
  rw [Finmap.mem_iff, regSt_H]
  by_cases hc : Store.InRegion a p n <;> simp [hc]

theorem regSt_R (p : Int) (n : Nat) (f : Int → Int) (q : Int) : (regSt p n f).R.lookup q = if q = p then some n else none := by
  show (Finmap.singleton p n : Finmap (fun _ : Int => Nat)).lookup q = _
  by_cases hq : q = p
  · subst hq; rw [Finmap.lookup_singleton_eq, if_pos rfl]
  · rw [if_neg hq]; exact Finmap.lookup_eq_none.2 (by rw [Finmap.mem_singleton]; exact hq)

theorem mem_regSt_R (p : Int) (n : Nat) (f : Int → Int) (q : Int) : q ∈ (regSt p n f).R ↔ q = p := by
  rw [Finmap.mem_iff, regSt_R]
  by_cases hq : q = p <;> simp [hq]

/-- Two region stores whose bases differ and whose intervals do not meet are disjoint. -/
theorem regSt_disj {p q : Int} {n m : Nat} {f g : Int → Int} (hpq : p ≠ q) (h : ∀ a, Store.InRegion a p n → ¬ Store.InRegion a q m) :
    Store.Disj (regSt p n f) (regSt q m g) := by
  refine ⟨fun a ha hb => ?_, fun x ha hb => ?_⟩
  · rw [mem_regSt_H] at ha hb; exact h a ha hb
  · rw [mem_regSt_R] at ha hb; exact hpq (ha.symm.trans hb)

theorem disj_union_left {σ₁ σ₂ σ₃ : Store} (h₁ : Store.Disj σ₁ σ₃) (h₂ : Store.Disj σ₂ σ₃) : Store.Disj (σ₁ ⊎ σ₂) σ₃ :=
  ⟨(Finmap.disjoint_union_left _ _ _).2 ⟨h₁.1, h₂.1⟩, (Finmap.disjoint_union_left _ _ _).2 ⟨h₁.2, h₂.2⟩⟩

/-- The union of three region stores. -/
def st3 (p₁ : Int) (n₁ : Nat) (f₁ : Int → Int) (p₂ : Int) (n₂ : Nat) (f₂ : Int → Int) (p₃ : Int) (n₃ : Nat) (f₃ : Int → Int) : Store :=
  (regSt p₁ n₁ f₁ ⊎ regSt p₂ n₂ f₂) ⊎ regSt p₃ n₃ f₃

section
variable {p₁ p₂ p₃ : Int} {n₁ n₂ n₃ : Nat} {f₁ f₂ f₃ : Int → Int}

theorem st3_R (q : Int) :
    (st3 p₁ n₁ f₁ p₂ n₂ f₂ p₃ n₃ f₃).R.lookup q =
      if q = p₁ then some n₁ else if q = p₂ then some n₂ else if q = p₃ then some n₃ else none := by
  show ((regSt p₁ n₁ f₁).R ∪ (regSt p₂ n₂ f₂).R ∪ (regSt p₃ n₃ f₃).R).lookup q = _
  by_cases h1 : q = p₁
  · rw [Finmap.lookup_union_left (Finmap.mem_union.2 (.inl ((mem_regSt_R _ _ _ _).2 h1))),
      Finmap.lookup_union_left ((mem_regSt_R _ _ _ _).2 h1), regSt_R, if_pos h1, if_pos h1]
  by_cases h2 : q = p₂
  · rw [Finmap.lookup_union_left (Finmap.mem_union.2 (.inr ((mem_regSt_R _ _ _ _).2 h2))),
      Finmap.lookup_union_right (fun h => h1 ((mem_regSt_R _ _ _ _).1 h)), regSt_R, if_pos h2, if_neg h1, if_pos h2]
  rw [Finmap.lookup_union_right (fun h => by
      rcases Finmap.mem_union.1 h with h | h
      · exact h1 ((mem_regSt_R _ _ _ _).1 h)
      · exact h2 ((mem_regSt_R _ _ _ _).1 h)), regSt_R, if_neg h1, if_neg h2]

theorem st3_H (a : Int) :
    (st3 p₁ n₁ f₁ p₂ n₂ f₂ p₃ n₃ f₃).H.lookup a =
      if Store.InRegion a p₁ n₁ then some (f₁ a) else if Store.InRegion a p₂ n₂ then some (f₂ a)
      else if Store.InRegion a p₃ n₃ then some (f₃ a) else none := by
  show ((regSt p₁ n₁ f₁).H ∪ (regSt p₂ n₂ f₂).H ∪ (regSt p₃ n₃ f₃).H).lookup a = _
  by_cases h1 : Store.InRegion a p₁ n₁
  · rw [Finmap.lookup_union_left (Finmap.mem_union.2 (.inl ((mem_regSt_H _ _ _ _).2 h1))),
      Finmap.lookup_union_left ((mem_regSt_H _ _ _ _).2 h1), regSt_H, if_pos h1, if_pos h1]
  by_cases h2 : Store.InRegion a p₂ n₂
  · rw [Finmap.lookup_union_left (Finmap.mem_union.2 (.inr ((mem_regSt_H _ _ _ _).2 h2))),
      Finmap.lookup_union_right (fun h => h1 ((mem_regSt_H _ _ _ _).1 h)), regSt_H, if_pos h2, if_neg h1, if_pos h2]
  rw [Finmap.lookup_union_right (fun h => by
      rcases Finmap.mem_union.1 h with h | h
      · exact h1 ((mem_regSt_H _ _ _ _).1 h)
      · exact h2 ((mem_regSt_H _ _ _ _).1 h)), regSt_H, if_neg h1, if_neg h2]

/-- The three intervals, pairwise apart, as one premise. -/
def Apart3 (p₁ : Int) (n₁ : Nat) (p₂ : Int) (n₂ : Nat) (p₃ : Int) (n₃ : Nat) : Prop :=
  0 < n₁ ∧ 0 < n₂ ∧ 0 < n₃ ∧ (p₁ + n₁ ≤ p₂ ∨ p₂ + n₂ ≤ p₁) ∧ (p₁ + n₁ ≤ p₃ ∨ p₃ + n₃ ≤ p₁) ∧ (p₂ + n₂ ≤ p₃ ∨ p₃ + n₃ ≤ p₂)

theorem st3_wf (h : Apart3 p₁ n₁ p₂ n₂ p₃ n₃) : (st3 p₁ n₁ f₁ p₂ n₂ f₂ p₃ n₃ f₃).WF := by
  obtain ⟨h1, h2, h3, a12, a13, a23⟩ := h
  refine ⟨fun p n hp => ?_, fun p q n m hp hq hpq a ha hb => ?_, fun a => ?_⟩
  · rw [st3_R] at hp
    split_ifs at hp <;> cases hp <;> omega
  · rw [st3_R] at hp hq
    unfold Store.InRegion at ha hb
    split_ifs at hp hq <;> cases hp <;> cases hq <;> first | (subst_vars; exact hpq rfl) | omega
  · rw [Finmap.mem_iff, st3_H]
    constructor
    · rintro ⟨v, hv⟩
      split_ifs at hv with g1 g2 g3
      · exact ⟨p₁, n₁, by rw [st3_R, if_pos rfl], g1⟩
      · refine ⟨p₂, n₂, ?_, g2⟩; rw [st3_R]
        have : p₂ ≠ p₁ := by unfold Store.InRegion at g2; omega
        rw [if_neg this, if_pos rfl]
      · refine ⟨p₃, n₃, ?_, g3⟩; rw [st3_R]
        have e1 : p₃ ≠ p₁ := by unfold Store.InRegion at g3; omega
        have e2 : p₃ ≠ p₂ := by unfold Store.InRegion at g3; omega
        rw [if_neg e1, if_neg e2, if_pos rfl]
    · rintro ⟨p, n, hp, ha⟩
      rw [st3_R] at hp
      split_ifs at hp with g1 g2 g3 <;> cases hp
      · rw [if_pos (g1 ▸ ha)]; exact ⟨_, rfl⟩
      · by_cases k1 : Store.InRegion a p₁ n₁
        · rw [if_pos k1]; exact ⟨_, rfl⟩
        · rw [if_neg k1, if_pos (g2 ▸ ha)]; exact ⟨_, rfl⟩
      · by_cases k1 : Store.InRegion a p₁ n₁
        · rw [if_pos k1]; exact ⟨_, rfl⟩
        · by_cases k2 : Store.InRegion a p₂ n₂
          · rw [if_neg k1, if_pos k2]; exact ⟨_, rfl⟩
          · rw [if_neg k1, if_neg k2, if_pos (g3 ▸ ha)]; exact ⟨_, rfl⟩

theorem st3_placed (h₁ : 0 ≤ p₁ ∧ p₁ + n₁ ≤ 2 ^ 60) (h₂ : 0 ≤ p₂ ∧ p₂ + n₂ ≤ 2 ^ 60) (h₃ : 0 ≤ p₃ ∧ p₃ + n₃ ≤ 2 ^ 60) :
    Placed (st3 p₁ n₁ f₁ p₂ n₂ f₂ p₃ n₃ f₃) := by
  intro p n hp
  rw [st3_R] at hp
  split_ifs at hp <;> cases hp <;> subst_vars <;> assumption

theorem st3_cells (h₁ : ∀ a, Store.InRegion a p₁ n₁ → inRange (f₁ a) = true) (h₂ : ∀ a, Store.InRegion a p₂ n₂ → inRange (f₂ a) = true)
    (h₃ : ∀ a, Store.InRegion a p₃ n₃ → inRange (f₃ a) = true) : CellsInR (st3 p₁ n₁ f₁ p₂ n₂ f₂ p₃ n₃ f₃) := by
  intro a v hv
  rw [st3_H] at hv
  split_ifs at hv with g1 g2 g3 <;> cases hv
  · exact h₁ a g1
  · exact h₂ a g2
  · exact h₃ a g3

/-- The first two as `∗`, the third disjoint from them: the shape of `crc32_x86_fn`'s store premises. -/
theorem st3_sep (h : Apart3 p₁ n₁ p₂ n₂ p₃ n₃) :
    (RegionAt p₁ n₁ f₁ ∗ RegionAt p₂ n₂ f₂) (regSt p₁ n₁ f₁ ⊎ regSt p₂ n₂ f₂) ∧
      Store.Disj (regSt p₁ n₁ f₁ ⊎ regSt p₂ n₂ f₂) (regSt p₃ n₃ f₃) := by
  obtain ⟨h1, h2, h3, a12, a13, a23⟩ := h
  refine ⟨⟨_, _, regSt_disj ?_ ?_, rfl, regSt_at _ _ _, regSt_at _ _ _⟩, disj_union_left (regSt_disj ?_ ?_) (regSt_disj ?_ ?_)⟩ <;>
    first | (intro e; subst e; omega) | (intro a ha hb; unfold Store.InRegion at ha hb; omega)

end

end Brownfield.WS

#print axioms Brownfield.WS.lookup_fillF
#print axioms Brownfield.WS.regSt_at
#print axioms Brownfield.WS.st3_R
#print axioms Brownfield.WS.st3_H
#print axioms Brownfield.WS.st3_wf
#print axioms Brownfield.WS.st3_placed
#print axioms Brownfield.WS.st3_cells
#print axioms Brownfield.WS.st3_sep
