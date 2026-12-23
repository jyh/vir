/-
  STATUS-vir row 842 (PREDICTIONS-DN-H §0): DIVERGENCE FROM A PERIODIC IR RUN, generic (no musl in it).
  `Triple` is fault-freedom plus PARTIAL correctness, so a run that never stops satisfies every triple whose precondition its store
  meets: a hang is stated outside Triple, as "every configuration the ⟶₂ run reaches has a step" (no `ret`, no fault).
  The route: the IR is a step FUNCTION, so an IR run that is back at a state c after p + 1 steps never stops (the CYCLE LEMMA,
  from `IRN.det_stuck`: a stopped run bounds every run from its start); two kernel facts about the step-bounded `runIR` give
  such a cycle; and the compiler's S1 theorem carries it back to ⟶₂ in the direction its converse already uses (a ⟶₂ run that
  STOPS forces the IR run to stop: a `ret` whose atom evaluates gives `done`, part (1); one whose atom does not, a stuck `run`
  state, by `sim_n` + `match_ret_none`; a fault, a stuck `run` state, part (2)).
-/
import Brownfield.Refute
import VIRC.Converse

namespace Brownfield.DIV
open VIRC VIRL1 VIRL2

/-! ## runIR composes -/

theorem runIR_stop {s : St × Store} (h : stepIR s = none) : ∀ k, runIR k s = s
  | 0 => rfl
  | k + 1 => by simp [runIR, h]

theorem runIR_succ_of_step {s s' : St × Store} (h : stepIR s = some s') (k : Nat) : runIR (k + 1) s = runIR k s' := by
  simp [runIR, h]

theorem runIR_add : ∀ (a b : Nat) (s : St × Store), runIR (a + b) s = runIR b (runIR a s)
  | 0, b, s => by simp [runIR]
  | a + 1, b, s => by
    cases h : stepIR s with
    | none => simp only [runIR_stop h]
    | some s' => rw [Nat.add_right_comm, runIR_succ_of_step h, runIR_succ_of_step h, runIR_add a b s']

/-! ## THE CYCLE LEMMA -/

/-- A cycle of q steps at c, taken j times after reaching c. -/
theorem irn_iter {s₀ c : St × Store} {k q : Nat} (hk : IRN k s₀ c) (hc : IRN q c c) : ∀ j, IRN (k + j * q) s₀ c
  | 0 => by simpa using hk
  | j + 1 => by
    have h := IRN.trans (irn_iter hk hc j) hc
    have e : k + (j + 1) * q = k + j * q + q := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e]; exact h

/-- **THE CYCLE LEMMA.** An IR run that reaches a state c from which c recurs after p + 1 steps never stops: no state it
  reaches lacks a step (neither `done` nor S1's fault). A stopped run at n bounds every run from s₀ by n; the cycle gives one of
  length k + (n + 1)(p + 1) > n. -/
theorem irn_cycle_never_stops {s₀ c : St × Store} {k p : Nat} (hk : IRN k s₀ c) (hc : IRN (p + 1) c c) :
    ∀ n t, IRN n s₀ t → stepIR t ≠ none := by
  intro n t hn hst
  obtain ⟨hle, -⟩ := IRN.det_stuck hn hst (irn_iter hk hc (n + 1))
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

/-- The same, from two KERNEL facts about the step-bounded run: it has a step at K, and it is back at K after p + 1 more. -/
theorem never_stops_of_runIR_cycle (s₀ : St × Store) (K p : Nat)
    (hs : (stepIR (runIR K s₀)).isSome = true) (heq : runIR (K + (p + 1)) s₀ = runIR K s₀) :
    ∀ n t, IRN n s₀ t → stepIR t ≠ none := by
  obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨m, hm⟩ := runIR_irn K s₀
  obtain ⟨m', hm'⟩ := runIR_irn p c₁
  have hback : runIR p c₁ = runIR K s₀ := by
    rw [← runIR_succ_of_step hc₁, ← runIR_add, heq]
  rw [hback] at hm'
  exact irn_cycle_never_stops hm (IRN.step hc₁ hm')

/-! ## THE LINK: an IR run that never stops means a ⟶₂ run that never stops -/

/-- **THE LINK.** For a program the compiler accepts, if no state of the IR run of `lowerT e` from σ lacks a step, then every
  configuration the ⟶₂ run of e from σ reaches has a step: it never returns and never faults. -/
theorem src_never_stops (e : Tm₂) (hok : Fragment.ok e = true) (σ : Store)
    (hI : ∀ n t, IRN n (.run (lowerT e) [] [], σ) t → stepIR t ≠ none) :
    ∀ S, Steps₂ (e, σ) S → ∃ S', Step₂ S S' := by
  intro S hS
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ S', ¬ Step₂ S S' := fun S' h => hno ⟨S', h⟩
  obtain ⟨t, σ₀⟩ := S
  by_cases hret : ∃ a, t = .ret a
  · obtain ⟨a, rfl⟩ := hret
    cases hw : Atom.eval a with
    | some w =>
      obtain ⟨n, hn⟩ := (s1_refines e hok σ).2.1 a σ₀ w hS hw
      exact hI n _ hn rfl
    | none =>
      obtain ⟨n, hn⟩ := SrcN.of_steps hS
      obtain ⟨m, I, -, hm, hmatch⟩ := sim_n hn (match_init e hok σ)
      obtain ⟨c, ρ, k, σ₁, rfl, hst⟩ := match_ret_none hmatch (a := a) rfl hw
      exact hI m _ hm hst
  · have hnt : ¬ t.IsTerminal := by
      clear hI hS hno hno'
      cases t <;> simp_all [Tm.IsTerminal]
    have hf : Faults (t, σ₀) := ⟨hnt, hno'⟩
    obtain ⟨n, c, ρ, k, σ', hn, hst⟩ := (s1_refines e hok σ).2.2.1 _ hS hf
    exact hI n _ hn hst

end Brownfield.DIV
