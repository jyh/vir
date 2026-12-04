/- Row 661 (O95, L3): `r6_seq`'s closed witness at n = 2 (`r6_seq_witness`, `count_one`: one emit against one token) and
   `r6_seqM_false`: r6_seq's statement is FALSE for FM, a router that never decrements (two emits, one token). -/
import VIRL3.TraceSeq
import VIRL2.Triples

/-! ## Row 661's closed witness (n = 2): two emitting frames from sender 0 against ONE token. Every run is decided (`rfl` on
    `run₂`, as Inequality.lean's `F_run`); the initial region and WF come from `alloc_axiom` at the decided alloc step and from
    `writeN_triple`. -/
namespace VIRL3.W661
open VIRL1 VIRL2 VIRL3

/-- The allocated 87-cell region at base 0, every cell 0. -/
def σA : Store := ((Store.alloc 87 Store.empty).map Prod.snd).getD Store.empty

set_option maxRecDepth 100000 in
theorem alloc_step : opStep .alloc [.const (.int 87)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), σA) := rfl

theorem σA_ok : RegionAt 0 87 (fun _ => 0) σA ∧ Store.WF σA := by
  obtain ⟨v, σq, hop, -, hwf, p, hv, hR⟩ := alloc_axiom 87 (by decide) Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact wf_empty)
  rw [alloc_step, Option.some.injEq, Prod.mk.injEq, Store.union_empty] at hop
  obtain ⟨h1, h2⟩ := hop
  rw [Store.union_empty] at hwf
  subst h2
  rw [← h1] at hv
  cases hv
  exact ⟨hR, hwf⟩

/-- The initial world: the ACL bit for (sender 0, topic 0) at A + 0 = 67, and ONE token in sender 0's bucket K + 0 = 83. -/
def g0 : Int → Int := fun a => if a = 67 then 1 else if a = 83 then 1 else 0

/-- The frame: LEN 24, the magic's four bytes (1297303345 = 49 + 256·71 + 65536·83 + 16777216·77), sender 0, topic 0. -/
def fr : Int → Int := fun a =>
  if a = 0 then 24 else if a = 3 then 49 else if a = 4 then 71 else if a = 5 then 83 else if a = 6 then 77 else 0

def σ0 : Store := (run₂ 90 (writeN 0 g0 87, σA)).2
def σw1 : Store := (run₂ 70 (writeN 0 fr 67, σ0)).2
def σ1 : Store := (run₂ 80 (closeAt 0 F, σw1)).2
def σw2 : Store := (run₂ 70 (writeN 0 fr 67, σ1)).2
def σ2 : Store := (run₂ 80 (closeAt 0 F, σw2)).2

set_option maxRecDepth 100000 in
theorem fin0 : (run₂ 90 (writeN 0 g0 87, σA)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finw1 : (run₂ 70 (writeN 0 fr 67, σ0)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finc1 : (run₂ 80 (closeAt 0 F, σw1)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finw2 : (run₂ 70 (writeN 0 fr 67, σ1)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finc2 : (run₂ 80 (closeAt 0 F, σw2)).1 = .ret (.const (.cap 0)) := rfl

/-- A decided run as a ⟶₂ run (D's `src_steps` form). -/
theorem steps_of {n : Nat} {c : Config} {a : Atom₂} (h : (run₂ n c).1 = .ret a) : Steps₂ c (.ret a, (run₂ n c).2) :=
  Eq.mp (congrArg (Steps₂ c) (Prod.ext h rfl)) (run₂_steps n c)

/-- The initial store is exactly the region at 0, holding g0 (writeN's post, read on the whole store). -/
theorem σ0_ok : RegionAt 0 87 (fun a => if 0 ≤ a ∧ a < 0 + ((87 : Nat) : Int) then g0 a else (fun _ => 0) a) σ0 ∧
    Store.WF σ0 := by
  obtain ⟨-, -, hwf, -, hR⟩ := triple_whole (writeN_triple 0 g0 87 (fun _ => 0) (le_refl _)) σA_ok.1 σA_ok.2
    (steps_of fin0)
  exact ⟨hR, hwf⟩

theorem fr_inRange : InRange 0 fr := by
  unfold InRange SvA TvA fr; decide

/-- The two calls, served. -/
theorem served2 : ∃ k, Served 0 0 [fr, fr] σ0 σ2 k :=
  ⟨_, .cons (steps_of finw1) (steps_of finc1) (.cons (steps_of finw2) (steps_of finc2) (.nil σ2))⟩

/-- **r6_seq witness (n = 2).** Every premise of `r6_seq` at one closed configuration, and its conclusion there: the emits for
    sender 0 over the two served calls are at most the ONE token of the initial store. -/
theorem r6_seq_witness : ∃ k f, Served 0 0 [fr, fr] σ0 σ2 k ∧ RegionAt 0 87 f σ0 ∧ Store.WF σ0 ∧
    (∀ x ∈ [fr, fr], InRange 0 x) ∧ f (0 + (83 + 0)) = 1 ∧ (k : Int) ≤ f (0 + (83 + 0)) := by
  obtain ⟨k, hS⟩ := served2
  have hin : ∀ x ∈ [fr, fr], InRange 0 x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; subst hx; exact fr_inRange
  have hb : (fun a => if 0 ≤ a ∧ a < 0 + ((87 : Nat) : Int) then g0 a else (fun _ => 0) a) (0 + (83 + 0)) = 1 := by
    simp [g0]
  exact ⟨k, _, hS, σ0_ok.1, σ0_ok.2, hin, hb,
    r6_seq (by omega) (by omega) hS _ σ0_ok.1 σ0_ok.2 hin (by simp [g0])⟩

set_option maxRecDepth 100000 in
/-- The counter COUNTS: at the first call's pre-call store, F emits for sender 0 (read from the store's cells, decided). -/
theorem emits1 : Emits (cells σw1) 0 ∧ SvA (cells σw1) 0 = 0 := by
  unfold Emits MgA SvA aclA bktA; decide

set_option maxRecDepth 100000 in
/-- At the second call's pre-call store, F does not emit: the one token was spent by the first call (decided). -/
theorem emits2 : ¬ (Emits (cells σw2) 0 ∧ SvA (cells σw2) 0 = 0) := by
  unfold Emits MgA SvA aclA bktA; decide

/-- **The bound is tight at the witness:** the two served calls count exactly ONE emit, against ONE token. -/
theorem count_one : Served 0 0 [fr, fr] σ0 σ2 1 := by
  have h := Served.cons (p := 0) (s := 0) (σw := σw1) (σ₁ := σ1) (steps_of finw1) (steps_of finc1)
    (Served.cons (σw := σw2) (σ₁ := σ2) (steps_of finw2) (steps_of finc2) (Served.nil σ2))
  rw [if_pos emits1, if_neg emits2] at h
  exact h

end VIRL3.W661

#print axioms VIRL3.W661.r6_seq_witness
#print axioms VIRL3.W661.count_one

namespace VIRL3
open VIRL1 VIRL2 Classical

def FnM : NT :=
  .op "n" tint .load [.v "w", .i 0] <|
  .ite (le (.i 24) (.v "n"))
    (RD32 "w" 0 "magic" <| RD32 "w" 4 "sender" <| RD32 "w" 8 "topic" <|
      .op "a" tint .load [.v "w", add (.i A) (add (mul (.v "sender") (.i NTp)) (.v "topic"))] <|
      .op "t" tint .load [.v "w", add (.i K) (.v "sender")] <|
      .ite (conj (eq (.v "magic") (.i MAGIC)) (conj (eq (.v "a") (.i 1)) (lt (.i 0) (.v "t"))))
        (.op "w1" tcap .store [.v "w", add (.i K) (.v "sender"), .v "t"] (EMIT "w1"))
        (EXIT "w" 2))
    (EXIT "w" 1)

def FM : Tm₂ := FnM.c ["w"]

/-- n calls of FM, each after the caller's write of the next frame, all as ⟶₂ runs on the whole store; k counts the calls whose
    ACTUAL pre-call store makes FM emit for sender s. -/
inductive ServedM (p s : Int) : List (Int → Int) → Store → Store → Nat → Prop
  | nil (σ : Store) : ServedM p s [] σ σ 0
  | cons {fr : Int → Int} {frs : List (Int → Int)} {σ σw σ₁ σ' : Store} {a b : Atom₂} {k : Nat}
      (hw : Steps₂ (writeN p fr 67, σ) (.ret a, σw)) (hc : Steps₂ (closeAt p FM, σw) (.ret b, σ₁))
      (hr : ServedM p s frs σ₁ σ' k) :
      ServedM p s (fr :: frs) σ σ' ((if Emits (cells σw) p ∧ SvA (cells σw) p = s then 1 else 0) + k)

end VIRL3

/-! ## Row 661: `r6_seq`'s statement is FALSE for FM, the router that never decrements. Served at the witness's closed
    configuration, FM counts TWO emits for sender 0 against ONE token. -/
namespace VIRL3.W661
open VIRL1 VIRL2 VIRL3

def σ1M : Store := (run₂ 80 (closeAt 0 FM, σw1)).2
def σw2M : Store := (run₂ 70 (writeN 0 fr 67, σ1M)).2
def σ2M : Store := (run₂ 80 (closeAt 0 FM, σw2M)).2

set_option maxRecDepth 100000 in
theorem finc1M : (run₂ 80 (closeAt 0 FM, σw1)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finw2M : (run₂ 70 (writeN 0 fr 67, σ1M)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finc2M : (run₂ 80 (closeAt 0 FM, σw2M)).1 = .ret (.const (.cap 0)) := rfl

set_option maxRecDepth 100000 in
/-- With FM the second call's pre-call store still holds the token, so F emits again (decided). -/
theorem emits2M : Emits (cells σw2M) 0 ∧ SvA (cells σw2M) 0 = 0 := by
  unfold Emits MgA SvA aclA bktA; decide

/-- FM served at the witness: TWO emits for sender 0. -/
theorem count_twoM : ServedM 0 0 [fr, fr] σ0 σ2M 2 := by
  have h := ServedM.cons (p := 0) (s := 0) (σw := σw1) (σ₁ := σ1M) (steps_of finw1) (steps_of finc1M)
    (ServedM.cons (σw := σw2M) (σ₁ := σ2M) (steps_of finw2M) (steps_of finc2M) (ServedM.nil σ2M))
  rw [if_pos emits1, if_pos emits2M] at h
  exact h

/-- **r6_seq's statement, for FM, is FALSE:** at the witness every premise holds and the conclusion fails (2 > 1). -/
theorem r6_seqM_false : ¬ (∀ {frs : List (Int → Int)} {σ σ' : Store} {k : Nat}, ServedM 0 0 frs σ σ' k →
      ∀ (f : Int → Int), RegionAt 0 87 f σ → Store.WF σ → (∀ fr ∈ frs, InRange 0 fr) → 0 ≤ f (0 + (83 + 0)) →
        (k : Int) ≤ f (0 + (83 + 0))) := by
  intro h
  have hin : ∀ x ∈ [fr, fr], InRange 0 x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; subst hx; exact fr_inRange
  have := h count_twoM _ σ0_ok.1 σ0_ok.2 hin (by simp [g0])
  simp [g0] at this

end VIRL3.W661

#print axioms VIRL3.W661.count_twoM
#print axioms VIRL3.W661.r6_seqM_false
