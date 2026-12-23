/-
  STATUS-vir row 860, PRICE-MUSL-ITEM5 (a) P5b: THE SPEC RELATION (hand-written; PREDICTIONS-MUSL-ITEM5-P5B).
  In packet part 5's domain (`dnDom1`, Brownfield/DnSpec1.lean), musl v1.1.1's walk `walk1` at v1.1.2's iteration bound is
  v1.1.2's spec `dnSpec` (Brownfield/DnSpec.lean); and an ended `walk1` keeps its result at any larger fuel.
  The two walks share every branch but the copy's room test: v1.1.1 refuses at `b + 1 > cap` (space clamped to 256), v1.1.2
  at `b + 1 > room - |out|` (space clamped to 254). Where v1.1.1 refuses, room ≤ cap makes v1.1.2 refuse too; where it
  copies, the COPY clause (`fits1`, |out| + b + 1 ≤ room) makes v1.1.2 copy too. Nothing else is needed: no B1, no bound on
  |out|.
-/
import Mathlib.Tactic.SplitIfs
import Brownfield.DnSpec1

namespace Brownfield.DNS

/-- v1.1.2's clamped room never exceeds v1.1.1's clamped space. -/
theorem room254_le_cap256 (space : Int) :
    (if space > 254 then 254 else space) ≤ (if space > 256 then 256 else space) := by
  split_ifs <;> omega

/-- The two walks in step: where `walk1` ends within `n` and every label it copies fits `room`, it is `walk` at `n`. -/
theorem walk1_eq_walk (msg : List Int) (en src cap room : Int) (hrc : room ≤ cap) :
    ∀ (n : Nat) (p : Int) (out : List Int) (ln : Int),
      (walk1 msg en src cap n p out ln).isSome = true →
      fits1 msg en cap room n p out = true →
      walk1 msg en src cap n p out ln = some (walk msg en src room n p out ln) := by
  intro n
  induction n with
  | zero =>
    intro p out ln hs _
    simp [walk1] at hs
  | succ n ih =>
    intro p out ln hs hf
    simp only [walk1, walk, fits1] at hs hf ⊢
    split_ifs at hs hf ⊢
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at hf)
    all_goals first
      | rfl
      | exact ih _ _ _ hs hf
      | exact ih _ _ _ hs hf.2
      | omega

/-- P5b: in the domain, v1.1.1 at v1.1.2's bound is v1.1.2's spec. -/
theorem dnSpec1_dom (msg : List Int) (en src space : Int) (h : dnDom1 msg en src space) :
    dnSpec1 msg en src space (dnBound en) = some (dnSpec msg en src space) := by
  obtain ⟨hE, hF⟩ := h
  unfold dnEnds1 dnSpec1 at hE
  unfold dnFits1 at hF
  unfold dnSpec1 dnSpec
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0] at hE hF
    rw [if_neg h0, if_neg h0]
    exact walk1_eq_walk msg en src _ _ (room254_le_cap256 space) (dnBound en) src [] (-1) hE hF

/-- P5b on the whole observable outcome (the return value and dest's `space` cells). -/
theorem dnOut1_dom (msg : List Int) (en src space : Int) (h : dnDom1 msg en src space) :
    dnOut1 msg en src space (dnBound en) = some (dnOut msg en src space) := by
  have e := dnSpec1_dom msg en src space h
  unfold dnOut1
  rw [e]
  all_goals rfl

/-- Fuel monotonicity: a `walk1` that has ended within `n` ends the same within any `m ≥ n`. -/
theorem walk1_mono (msg : List Int) (en src cap : Int) :
    ∀ (n m : Nat) (p : Int) (out : List Int) (ln : Int) (r : Int × List Int),
      walk1 msg en src cap n p out ln = some r → n ≤ m →
      walk1 msg en src cap m p out ln = some r := by
  intro n
  induction n with
  | zero =>
    intro m p out ln r h _
    simp [walk1] at h
  | succ n ih =>
    intro m p out ln r h hnm
    cases m with
    | zero => omega
    | succ k =>
      have hk : n ≤ k := by omega
      simp only [walk1] at h ⊢
      split_ifs at h ⊢
      all_goals first
        | exact h
        | exact ih _ _ _ _ _ h hk

/-- Fuel monotonicity for the whole of v1.1.1's spec. -/
theorem dnSpec1_mono (msg : List Int) (en src space : Int) (n m : Nat) (r : Int × List Int)
    (h : dnSpec1 msg en src space n = some r) (hnm : n ≤ m) :
    dnSpec1 msg en src space m = some r := by
  unfold dnSpec1 at h ⊢
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0] at h ⊢
    exact h
  · rw [if_neg h0] at h ⊢
    exact walk1_mono msg en src _ n m src [] (-1) r h hnm

/-- In the domain, v1.1.1 at any fuel from v1.1.2's bound on is v1.1.2's spec. -/
theorem dnSpec1_dom_ge (msg : List Int) (en src space : Int) (h : dnDom1 msg en src space) (m : Nat)
    (hm : dnBound en ≤ m) : dnSpec1 msg en src space m = some (dnSpec msg en src space) :=
  dnSpec1_mono msg en src space (dnBound en) m _ (dnSpec1_dom msg en src space h) hm

/-- In the domain, whatever v1.1.1 returns at any fuel is v1.1.2's spec (the form P5d rewrites with). -/
theorem dnSpec1_dom_unique (msg : List Int) (en src space : Int) (h : dnDom1 msg en src space) (n : Nat)
    (r : Int × List Int) (hr : dnSpec1 msg en src space n = some r) : r = dnSpec msg en src space := by
  have h1 := dnSpec1_mono msg en src space n (n + dnBound en) r hr (by omega)
  have h2 := dnSpec1_dom_ge msg en src space h (n + dnBound en) (by omega)
  rw [h1] at h2
  exact Option.some.inj h2

/-! Witnesses: each theorem above at D2 (census T6, the plain name "a"), where its hypotheses hold. -/

open Brownfield.DNW in
/-- W1 (`dnSpec1_dom`, through `walk1_eq_walk` and `room254_le_cap256`). -/
example : dnSpec1 msgD2 endD2 srcD2 spaceD2 (dnBound endD2) = some (dnSpec msgD2 endD2 srcD2 spaceD2) :=
  dnSpec1_dom _ _ _ _ (by decide +kernel)

open Brownfield.DNW in
/-- W2 (`dnOut1_dom`). -/
example : dnOut1 msgD2 endD2 srcD2 spaceD2 (dnBound endD2) = some (dnOut msgD2 endD2 srcD2 spaceD2) :=
  dnOut1_dom _ _ _ _ (by decide +kernel)

open Brownfield.DNW in
/-- W3 (`dnSpec1_dom_ge`, through `dnSpec1_mono` and `walk1_mono`): at fuel `en` = 3, past the bound 2. -/
example : dnSpec1 msgD2 endD2 srcD2 spaceD2 endD2.toNat = some (dnSpec msgD2 endD2 srcD2 spaceD2) :=
  dnSpec1_dom_ge _ _ _ _ (by decide +kernel) _ (by decide +kernel)

open Brownfield.DNW in
/-- W4 (`dnSpec1_dom_unique`): v1.1.1's return at fuel `en` (3 and "a" NUL-ended, P5a's head example) is the spec. -/
example : ((3 : Int), [(97 : Int), 0]) = dnSpec msgD2 endD2 srcD2 spaceD2 :=
  dnSpec1_dom_unique _ _ _ _ (by decide +kernel) endD2.toNat _ (by decide +kernel)

end Brownfield.DNS

#print axioms Brownfield.DNS.room254_le_cap256
#print axioms Brownfield.DNS.walk1_eq_walk
#print axioms Brownfield.DNS.dnSpec1_dom
#print axioms Brownfield.DNS.dnOut1_dom
#print axioms Brownfield.DNS.walk1_mono
#print axioms Brownfield.DNS.dnSpec1_mono
#print axioms Brownfield.DNS.dnSpec1_dom_ge
#print axioms Brownfield.DNS.dnSpec1_dom_unique
