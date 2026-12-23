/-
  STATUS-vir row 807 (b), part (i) (copied from attempts/StoreUnionProbe.lean at bf-857): GENERIC store facts for a closed witness with several
  regions. A one-region store (`RegionAt`) is WF, Placed and CellsInR; the union of two stores whose regions are APART is
  WF, Placed and CellsInR, and the two are disjoint; apartness distributes over a union on either side. X86WitEj proves
  these fact by fact for its two regions; with four regions the hand form grows by pairs. Names no program.
-/
import Brownfield.S2B.LoaderB

namespace Brownfield.STU
open VIRL1 VIRL2 VIRC Brownfield.LoaderB

/-- No cell lies in a region of each store. -/
def Apart (σ₁ σ₂ : Store) : Prop :=
  ∀ p n q m, σ₁.R.lookup p = some n → σ₂.R.lookup q = some m → ∀ a, Store.InRegion a p n → ¬ Store.InRegion a q m

/-! ### Lookups in a union -/

theorem lookupU {σ₁ σ₂ : Store} {p : Int} {n : Nat} (h : (σ₁ ⊎ σ₂).R.lookup p = some n) :
    σ₁.R.lookup p = some n ∨ σ₂.R.lookup p = some n := by
  have e : (σ₁ ⊎ σ₂).R = σ₁.R ∪ σ₂.R := rfl
  rw [e] at h
  by_cases hm : p ∈ σ₁.R
  · rw [Finmap.lookup_union_left hm] at h; exact Or.inl h
  · rw [Finmap.lookup_union_right hm] at h; exact Or.inr h

theorem lookupUH {σ₁ σ₂ : Store} {a v : Int} (h : (σ₁ ⊎ σ₂).H.lookup a = some v) :
    σ₁.H.lookup a = some v ∨ σ₂.H.lookup a = some v := by
  have e : (σ₁ ⊎ σ₂).H = σ₁.H ∪ σ₂.H := rfl
  rw [e] at h
  by_cases hm : a ∈ σ₁.H
  · rw [Finmap.lookup_union_left hm] at h; exact Or.inl h
  · rw [Finmap.lookup_union_right hm] at h; exact Or.inr h

theorem inR_self {p : Int} {n : Nat} (h : 0 < n) : Store.InRegion p p n := by
  unfold Store.InRegion; omega

/-- A base live on the right is not live on the left, when the two are apart and WF. -/
theorem notMemR {σ₁ σ₂ : Store} (h1 : σ₁.WF) (h2 : σ₂.WF) (hap : Apart σ₁ σ₂) {p : Int} {m : Nat}
    (hq : σ₂.R.lookup p = some m) : p ∉ σ₁.R := by
  intro hm
  obtain ⟨n, hn⟩ := Finmap.mem_iff.1 hm
  exact hap p n p m hn hq p (inR_self (h1.pos p n hn)) (inR_self (h2.pos p m hq))

theorem lookupR_left {σ₁ σ₂ : Store} {p : Int} {n : Nat} (h : σ₁.R.lookup p = some n) :
    (σ₁ ⊎ σ₂).R.lookup p = some n := by
  show (σ₁.R ∪ σ₂.R).lookup p = _
  rw [Finmap.lookup_union_left (Finmap.mem_iff.2 ⟨n, h⟩)]
  exact h

theorem lookupR_right {σ₁ σ₂ : Store} (h1 : σ₁.WF) (h2 : σ₂.WF) (hap : Apart σ₁ σ₂) {p : Int} {m : Nat}
    (h : σ₂.R.lookup p = some m) : (σ₁ ⊎ σ₂).R.lookup p = some m := by
  show (σ₁.R ∪ σ₂.R).lookup p = _
  rw [Finmap.lookup_union_right (notMemR h1 h2 hap h)]
  exact h

/-! ### The union of two apart stores -/

theorem wf_union {σ₁ σ₂ : Store} (h1 : σ₁.WF) (h2 : σ₂.WF) (hap : Apart σ₁ σ₂) : (σ₁ ⊎ σ₂).WF where
  pos := fun p n h => by
    rcases lookupU h with h | h
    · exact h1.pos p n h
    · exact h2.pos p n h
  disj := fun p q n m hp hq hne a ha hb => by
    rcases lookupU hp with hp | hp <;> rcases lookupU hq with hq | hq
    · exact h1.disj p q n m hp hq hne a ha hb
    · exact hap p n q m hp hq a ha hb
    · exact hap q m p n hq hp a hb ha
    · exact h2.disj p q n m hp hq hne a ha hb
  domH := fun a => by
    show a ∈ σ₁.H ∪ σ₂.H ↔ _
    rw [Finmap.mem_union, h1.domH a, h2.domH a]
    constructor
    · rintro (⟨p, n, hp, hin⟩ | ⟨p, n, hp, hin⟩)
      · exact ⟨p, n, lookupR_left hp, hin⟩
      · exact ⟨p, n, lookupR_right h1 h2 hap hp, hin⟩
    · rintro ⟨p, n, hp, hin⟩
      rcases lookupU hp with hp | hp
      · exact Or.inl ⟨p, n, hp, hin⟩
      · exact Or.inr ⟨p, n, hp, hin⟩

theorem placed_union {σ₁ σ₂ : Store} (h1 : Placed σ₁) (h2 : Placed σ₂) : Placed (σ₁ ⊎ σ₂) := fun p n h => by
  rcases lookupU h with h | h
  · exact h1 p n h
  · exact h2 p n h

theorem cells_union {σ₁ σ₂ : Store} (h1 : CellsInR σ₁) (h2 : CellsInR σ₂) : CellsInR (σ₁ ⊎ σ₂) := fun a v h => by
  rcases lookupUH h with h | h
  · exact h1 a v h
  · exact h2 a v h

theorem disj_of_apart {σ₁ σ₂ : Store} (h1 : σ₁.WF) (h2 : σ₂.WF) (hap : Apart σ₁ σ₂) : Store.Disj σ₁ σ₂ := by
  refine ⟨fun a ha hb => ?_, fun p ha hb => ?_⟩
  · obtain ⟨p, n, hp, hin1⟩ := (h1.domH a).1 ha
    obtain ⟨q, m, hq, hin2⟩ := (h2.domH a).1 hb
    exact hap p n q m hp hq a hin1 hin2
  · obtain ⟨m, hm⟩ := Finmap.mem_iff.1 hb
    exact notMemR h1 h2 hap hm ha

theorem apart_union_right {σ₁ σ₂ σ₃ : Store} (h12 : Apart σ₁ σ₂) (h13 : Apart σ₁ σ₃) : Apart σ₁ (σ₂ ⊎ σ₃) :=
  fun p n q m hp hq a ha hb => by
    rcases lookupU hq with hq | hq
    · exact h12 p n q m hp hq a ha hb
    · exact h13 p n q m hp hq a ha hb

theorem apart_union_left {σ₁ σ₂ σ₃ : Store} (h13 : Apart σ₁ σ₃) (h23 : Apart σ₂ σ₃) : Apart (σ₁ ⊎ σ₂) σ₃ :=
  fun p n q m hp hq a ha hb => by
    rcases lookupU hp with hp | hp
    · exact h13 p n q m hp hq a ha hb
    · exact h23 p n q m hp hq a ha hb

theorem union_empty (σ : Store) : σ ⊎ Store.empty = σ := by
  simp only [Store.union, Store.empty, Finmap.union_empty]

theorem disj_empty (σ : Store) : Store.Disj σ Store.empty :=
  ⟨fun _ _ h => Finmap.notMem_empty h, fun _ _ h => Finmap.notMem_empty h⟩

theorem sep_union {P Q : Assn} {σ₁ σ₂ : Store} (h : Store.Disj σ₁ σ₂) (hP : P σ₁) (hQ : Q σ₂) : (P ∗ Q) (σ₁ ⊎ σ₂) :=
  ⟨σ₁, σ₂, h, rfl, hP, hQ⟩

/-! ### One region -/

theorem singleton_inv {p q : Int} {n m : Nat} (h : (Finmap.singleton (β := fun _ : Int => Nat) p n).lookup q = some m) :
    q = p ∧ m = n := by
  by_cases hq : q = p
  · subst hq; rw [Finmap.lookup_singleton_eq] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · have : (Finmap.singleton (β := fun _ : Int => Nat) p n).lookup q = none :=
      Finmap.lookup_eq_none.mpr (by simp [Finmap.mem_singleton, hq])
    rw [this] at h; cases h

theorem region_inv {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (h : RegionAt p n f σ) {q : Int} {m : Nat}
    (hq : σ.R.lookup q = some m) : q = p ∧ m = n := by
  rw [h.1] at hq; exact singleton_inv hq

theorem region_lookup {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (h : RegionAt p n f σ) : σ.R.lookup p = some n := by
  rw [h.1]; exact Finmap.lookup_singleton_eq

theorem wf_region {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (hn : 0 < n) (h : RegionAt p n f σ) : σ.WF where
  pos := fun q m hq => by
    obtain ⟨-, rfl⟩ := region_inv h hq; exact hn
  disj := fun q₁ q₂ m₁ m₂ hq₁ hq₂ hne a _ _ => by
    obtain ⟨rfl, -⟩ := region_inv h hq₁
    obtain ⟨rfl, -⟩ := region_inv h hq₂
    exact absurd rfl hne
  domH := fun a => by
    rw [Finmap.mem_iff, h.2 a]
    constructor
    · rintro ⟨b, hb⟩
      by_cases hc : Store.InRegion a p n
      · exact ⟨p, n, region_lookup h, hc⟩
      · rw [if_neg hc] at hb; cases hb
    · rintro ⟨q, m, hq, hin⟩
      obtain ⟨rfl, rfl⟩ := region_inv h hq
      exact ⟨f a, if_pos hin⟩

theorem placed_region {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (h : RegionAt p n f σ) (h0 : 0 ≤ p)
    (h1 : p + n ≤ 2 ^ 60) : Placed σ := fun q m hq => by
  obtain ⟨rfl, rfl⟩ := region_inv h hq; exact ⟨h0, h1⟩

theorem cells_region {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (h : RegionAt p n f σ)
    (hf : ∀ a, Store.InRegion a p n → inRange (f a) = true) : CellsInR σ := fun a v hv => by
  rw [h.2 a] at hv
  by_cases hc : Store.InRegion a p n
  · rw [if_pos hc] at hv; obtain rfl := Option.some.inj hv; exact hf a hc
  · rw [if_neg hc] at hv; cases hv

theorem apart_region {p q : Int} {n m : Nat} {f g : Int → Int} {σ₁ σ₂ : Store} (h1 : RegionAt p n f σ₁)
    (h2 : RegionAt q m g σ₂) (hpq : p + n ≤ q ∨ q + m ≤ p) : Apart σ₁ σ₂ := fun p' n' q' m' hp hq a ha hb => by
  obtain ⟨rfl, rfl⟩ := region_inv h1 hp
  obtain ⟨rfl, rfl⟩ := region_inv h2 hq
  unfold Store.InRegion at ha hb
  omega

/-- A filled one-region store: n cells from p, each v. -/
def fillSt (p : Int) (n : Nat) (v : Int) : Store :=
  ⟨Store.fill ∅ p v n, Finmap.singleton (β := fun _ : Int => Nat) p n⟩

theorem region_fill (p : Int) (n : Nat) (v : Int) : RegionAt p n (fun _ => v) (fillSt p n v) := by
  refine ⟨rfl, fun a => ?_⟩
  show (Store.fill ∅ p v n).lookup a = _
  rw [Store.lookup_fill]
  simp [Store.InRegion]

end Brownfield.STU

#print axioms Brownfield.STU.wf_union
#print axioms Brownfield.STU.placed_union
#print axioms Brownfield.STU.cells_union
#print axioms Brownfield.STU.disj_of_apart
#print axioms Brownfield.STU.wf_region
#print axioms Brownfield.STU.apart_region
#print axioms Brownfield.STU.region_fill
