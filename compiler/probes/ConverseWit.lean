/- Row 686 (O95, compiler): CLOSED witnesses for the converse family, the last three non-E-C2 roots of the RESULTS-12..18 list
   (compiler/HEADLINE-APPS-RESULTS-2026-12-03.md): `s1_converse`, `compile_converse` and `s2_refines_noovf`, each applied with
   every premise proved, at ONE closed program P = (λx:int. x + 1) 5 (a call through the code table and one in-range add), the
   empty context and the empty store. The row's design named M1 or M5; neither is accepted (M1 allocates, which S2 rejects;
   M5's inner λ is not closed, which C2 rejects), so P is the library's own `run_call` program.
   The IR run and the word run are decided by evaluation and carried into `IRN` and `WN` by two bridges proved here (induction
   on the fuel). `InRangeRun` is decided by a Bool mirror of `StepInR` over every state the IR run reaches, with the mirror's
   soundness proved here and IR determinism (`irn_irOpt`) covering every run, not one.
   LIMITS: one program, closed (Γ₀ = []), at Store.empty with no live region, so `Layout` and `MemRel` hold vacuously and no
   region operation runs. -/
import VIRC
import VIRL2.Triples

namespace VIRC.W686
open VIRL1 VIRL2 VIRC

def i (n : Int) : Atom₂ := .const (.int n)
def add (a b : Atom₂) : Atom₂ := .prim .add [a, b]

/-- P = (λx:int. x + 1) 5. -/
def P : Tm₂ := .app (.lam tint (.ret (add (.var 0) (i 1)))) (i 5)

theorem me0 : Mask.empty ([] : List Bool) := by intro n; simp
theorem me1 : Mask.empty [false] := by intro n; cases n <;> simp

theorem P_typed : HasType₂ [] [] P tint :=
  .app me0 (.lam (Δ := [false]) rfl rfl me1 rfl (.ret me1 (.prim (.cons (.var rfl rfl) (.cons .int .nil))))) .int

/-! ## Bridge 1: IR runs by evaluation. `irOpt n s` is the n-th IR iterate, `none` if the run stops first. -/
def irOpt : Nat → St × Store → Option (St × Store)
  | 0, s => some s
  | n + 1, s => (stepIR s).bind (irOpt n)

theorem irOpt_irn : ∀ (n : Nat) (s t : St × Store), irOpt n s = some t → IRN n s t
  | 0, s, t, h => by cases (Option.some.inj h : s = t); exact .refl _
  | n + 1, s, t, h => by
      cases hs : stepIR s with
      | none => simp [irOpt, hs] at h
      | some s' =>
        have h' : irOpt n s' = some t := by simpa [irOpt, hs] using h
        exact .step hs (irOpt_irn n s' t h')

/-- IR determinism, as evaluation: every n-step run from s ends where `irOpt n s` says. -/
theorem irn_irOpt : ∀ {n s t}, IRN n s t → irOpt n s = some t
  | _, _, _, .refl _ => rfl
  | _, _, _, .step h r => by simp only [irOpt, h, Option.bind_some]; exact irn_irOpt r

theorem irOpt_none_mono : ∀ (N n : Nat) (s : St × Store), irOpt N s = none → N ≤ n → irOpt n s = none
  | 0, _, s, h, _ => by simp [irOpt] at h
  | N + 1, n, s, h, hle => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      cases hs : stepIR s with
      | none => simp [irOpt, hs]
      | some s' =>
        have h' : irOpt N s' = none := by simpa [irOpt, hs] using h
        simpa [irOpt, hs] using irOpt_none_mono N m s' h' (by omega)

/-! ## Bridge 2: word runs by evaluation. -/
def wOpt (T : Table) : Nat → WSt × WMem → Option (WSt × WMem)
  | 0, s => some s
  | n + 1, s => (stepW T s).bind (wOpt T n)

theorem wOpt_wn (T : Table) : ∀ (n : Nat) (s t : WSt × WMem), wOpt T n s = some t → WN T n s t
  | 0, s, t, h => by cases (Option.some.inj h : s = t); exact .refl _
  | n + 1, s, t, h => by
      cases hs : stepW T s with
      | none => simp [wOpt, hs] at h
      | some s' =>
        have h' : wOpt T n s' = some t := by simpa [wOpt, hs] using h
        exact .step hs (wOpt_wn T n s' t h')

/-! ## InRangeRun by a Bool mirror of StepInR. -/
def valInRb : VIRC.Val → Bool
  | .const (.int n) => inRange n
  | _ => true

theorem valInRb_sound (v : VIRC.Val) (h : valInRb v = true) : v.inR := by
  cases v with
  | const c => cases c <;> simp_all [valInRb, Val.inR]
  | _ => simp [Val.inR]

mutual
def opdInRb (ρ : List VIRC.Val) : Opd → Bool
  | .var _ => true
  | .const _ => true
  | .prim p os => opdInRLb ρ os && (Opd.eval ρ (.prim p os)).all valInRb
  | .code _ _ => true
  | .pair o₁ o₂ => opdInRb ρ o₁ && opdInRb ρ o₂
  | .fst o => opdInRb ρ o
  | .snd o => opdInRb ρ o
  | .inl o => opdInRb ρ o
  | .inr o => opdInRb ρ o
def opdInRLb (ρ : List VIRC.Val) : List Opd → Bool
  | [] => true
  | o :: os => opdInRb ρ o && opdInRLb ρ os
end

mutual
theorem opdInRb_sound (ρ : List VIRC.Val) : ∀ o : Opd, opdInRb ρ o = true → Opd.InR ρ o
  | .var _, _ => by simp [Opd.InR]
  | .const _, _ => by simp [Opd.InR]
  | .prim p os, h => by
      simp only [opdInRb, Bool.and_eq_true] at h
      simp only [Opd.InR]
      refine ⟨opdInRLb_sound ρ os h.1, fun v hv => ?_⟩
      have h2 := h.2
      rw [hv] at h2
      exact valInRb_sound v (by simpa [Option.all] using h2)
  | .code _ _, _ => by simp [Opd.InR]
  | .pair o₁ o₂, h => by
      simp only [opdInRb, Bool.and_eq_true] at h
      simp only [Opd.InR]
      exact ⟨opdInRb_sound ρ o₁ h.1, opdInRb_sound ρ o₂ h.2⟩
  | .fst o, h => by simp only [opdInRb] at h; simp only [Opd.InR]; exact opdInRb_sound ρ o h
  | .snd o, h => by simp only [opdInRb] at h; simp only [Opd.InR]; exact opdInRb_sound ρ o h
  | .inl o, h => by simp only [opdInRb] at h; simp only [Opd.InR]; exact opdInRb_sound ρ o h
  | .inr o, h => by simp only [opdInRb] at h; simp only [Opd.InR]; exact opdInRb_sound ρ o h
theorem opdInRLb_sound (ρ : List VIRC.Val) : ∀ os : List Opd, opdInRLb ρ os = true → Opd.InRL ρ os
  | [], _ => by simp [Opd.InRL]
  | o :: os, h => by
      simp only [opdInRLb, Bool.and_eq_true] at h
      simp only [Opd.InRL]
      exact ⟨opdInRb_sound ρ o h.1, opdInRLb_sound ρ os h.2⟩
end

def stepInRb : St × Store → Bool
  | (.run (.ret o) ρ _, _) => opdInRb ρ o
  | (.run (.letE _ _) _ _, _) => true
  | (.run (.letOp _ os _) ρ _, _) => opdInRLb ρ os
  | (.run (.app f x) ρ _, _) => opdInRb ρ f && opdInRb ρ x
  | (.run (.ite o _ _) ρ _, _) => opdInRb ρ o
  | (.run (.case o _ _) ρ _, _) => opdInRb ρ o
  | (.done _, _) => true

theorem stepInRb_sound : ∀ I : St × Store, stepInRb I = true → StepInR I
  | (.run (.ret o) ρ _, _), h => opdInRb_sound ρ o h
  | (.run (.letE _ _) _ _, _), _ => trivial
  | (.run (.letOp _ os _) ρ _, _), h => opdInRLb_sound ρ os h
  | (.run (.app f x) ρ _, _), h => by
      simp only [stepInRb, Bool.and_eq_true] at h
      exact ⟨opdInRb_sound ρ f h.1, opdInRb_sound ρ x h.2⟩
  | (.run (.ite o _ _) ρ _, _), h => opdInRb_sound ρ o h
  | (.run (.case o _ _) ρ _, _), h => opdInRb_sound ρ o h
  | (.done _, _), _ => trivial

/-- A run that stops within N steps, every state before N checked: `InRangeRun`, for EVERY run from I₀ (determinism). -/
theorem inRangeRun_of_check (I₀ : St × Store) (N : Nat) (hchk : ∀ n < N, (irOpt n I₀).all stepInRb = true)
    (hend : (irOpt N I₀).isNone = true) : InRangeRun I₀ := by
  intro n I h
  have e := irn_irOpt h
  by_cases hn : n < N
  · have hc := hchk n hn
    rw [e] at hc
    exact stepInRb_sound I (by simpa [Option.all] using hc)
  · rw [irOpt_none_mono N n I₀ (Option.isNone_iff_eq_none.mp hend) (by omega)] at e
    cases e

/-! ## The premises at P, Store.empty, the zero layout and the zero memory. -/
def lay0 : Int → W := fun _ => 0
def m0 : WMem := fun _ => 0

theorem layout0 : Layout Store.empty lay0 where
  wf := wf_empty
  fits := fun p n h => by simp [Store.empty] at h
  disj := fun p q n m h => by simp [Store.empty] at h
  cells := fun p n h => by simp [Store.empty] at h

theorem memrel0 : MemRel lay0 Store.empty m0 := fun p n h => by simp [Store.empty] at h

theorem good0 : Good [] := fun w hw => by simp at hw

/-- P's IR run FINISHES: 2 steps, with 6, at the empty store. -/
theorem hI : IRN 2 (.run (lowerT P) [] [], Store.empty) (.done (.const (.int 6)), Store.empty) := irOpt_irn 2 _ _ rfl

/-- P's word run FINISHES: 2 steps, with [6], memory untouched. -/
theorem hW : WN (lower2T [] P []).2 2 (.run (lower2T [] P []).1 [] [], m0) (.done [6], m0) := wOpt_wn _ 2 _ _ rfl

/-- Every state P's IR run reaches (the 3 states of its 2 steps) steps on in-range operands. -/
theorem hin : InRangeRun (.run (lowerT P) [] [], Store.empty) := inRangeRun_of_check _ 3 (by decide) (by decide)

/-- **s1_converse, closed:** P's IR run is matched by a ⟶₂ run of P. -/
def wS1 := s1_converse P (by decide) Store.empty hI

/-- **compile_converse, closed:** P's word run is matched by a ⟶₂ run of P, related at τ = int. -/
def wCC := compile_converse (lay := lay0) (σ := Store.empty) (m := m0) [] [] P tint [] [] P_typed (by decide) (by decide)
  (by decide) rfl good0 (by decide) .nil layout0 memrel0 hW

/-- **s2_refines_noovf, closed:** every premise proved, then applied to P's own IR run (so its ∀ is not read empty). -/
def wNO := s2_refines_noovf (lay := lay0) (σ := Store.empty) (m := m0) [] [] P tint [] [] P_typed (by decide) (by decide)
  (by decide) (by decide) .nil layout0 memrel0 hin

def wNO1 := wNO 2 _ _ hI

end VIRC.W686

#print axioms VIRC.W686.wS1
#print axioms VIRC.W686.wCC
#print axioms VIRC.W686.wNO
#print axioms VIRC.W686.wNO1
