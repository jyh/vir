/- Row 688 (O95, compiler): the converse family at a LIVE REGION, lifting row 686's limit (compiler/probes/ConverseWit.lean ran
   at the empty store, where `Layout` and `MemRel` hold vacuously). One region, base 0, two cells holding 7 and 42, laid out at
   address 64; the word memory holds them at 64 and 72. The program reads cell 1, writes it to cell 0 and returns the
   capability (its linear typing ends in `retCap`):
     Q = let v ← load(c, 1) in let c' ← store(c, 0, v) in ret c'      (Γ₀ = [cap], owned)
   `compile_converse` and `s2_refines_noovf` are applied at Q with the capability's value related by `EnvRel` at σ1;
   `s1_converse`, which takes closed programs, at Q instantiated by the library's `instL` at that capability.
   The bridges (irOpt/wOpt, IR determinism, the Bool mirror of StepInR) are copied VERBATIM from compiler/probes/ConverseWit.lean
   by script; two read-outs are added, so each run's final store and memory are the evaluation's own, never typed here.
   LIMITS: one region, one program; the store's cells are small ints. -/
import VIRC
import VIRL2.Triples

namespace VIRC.W688
open VIRL1 VIRL2 VIRC

def i (n : Int) : Atom₂ := .const (.int n)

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

/-! ## Read-outs: a finishing run with its final state taken from the evaluation. -/
theorem irOpt_get (n : Nat) (s : St × Store) (v : VIRC.Val) (h : (irOpt n s).map Prod.fst = some (.done v)) :
    IRN n s (.done v, ((irOpt n s).getD s).2) := by
  cases hh : irOpt n s with
  | none => rw [hh] at h; cases h
  | some t =>
    obtain ⟨t1, t2⟩ := t
    rw [hh] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact irOpt_irn n s _ hh

theorem wOpt_get (T : Table) (n : Nat) (s : WSt × WMem) (ws : List W) (h : (wOpt T n s).map Prod.fst = some (.done ws)) :
    WN T n s (.done ws, ((wOpt T n s).getD s).2) := by
  cases hh : wOpt T n s with
  | none => rw [hh] at h; cases h
  | some t =>
    obtain ⟨t1, t2⟩ := t
    rw [hh] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact wOpt_wn T n s _ hh

/-! ## The store: one region at base 0 of length 2, cells 7 and 42. -/
def R1 : Finmap (fun _ : Int => Nat) := (∅ : Finmap _).insert 0 2
def H1 : Finmap (fun _ : Int => Int) := ((∅ : Finmap _).insert 0 7).insert 1 42
def σ1 : Store := ⟨H1, R1⟩

theorem hR (p : Int) : σ1.R.lookup p = if p = 0 then some 2 else none := by
  by_cases h : p = 0
  · subst h; simp [σ1, R1]
  · simp [σ1, R1, h, Finmap.lookup_insert_of_ne]

theorem hH (a : Int) : σ1.H.lookup a = if a = 1 then some 42 else if a = 0 then some 7 else none := by
  by_cases h1 : a = 1
  · subst h1; simp [σ1, H1]
  · by_cases h0 : a = 0
    · subst h0; simp [σ1, H1, Finmap.lookup_insert_of_ne]
    · simp [σ1, H1, h1, h0, Finmap.lookup_insert_of_ne]

theorem hR_some {p : Int} {n : Nat} (h : σ1.R.lookup p = some n) : p = 0 ∧ n = 2 := by
  rw [hR] at h
  by_cases hp : p = 0
  · simp [hp] at h; exact ⟨hp, h.symm⟩
  · simp [hp] at h

theorem wf1 : σ1.WF where
  pos := fun p n h => by obtain ⟨-, rfl⟩ := hR_some h; decide
  disj := fun p q n m hp hq hne => by
    obtain ⟨rfl, -⟩ := hR_some hp; obtain ⟨rfl, -⟩ := hR_some hq; exact absurd rfl hne
  domH := fun a => by
    have hm : a ∈ σ1.H ↔ a = 1 ∨ a = 0 := by simp [σ1, H1, Finmap.mem_insert, Finmap.notMem_empty]
    rw [hm]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, 2, by simp [hR], by decide⟩
      · exact ⟨0, 2, by simp [hR], by decide⟩
    · rintro ⟨p, n, h, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := hR_some h
      omega

def lay1 : Int → W := fun _ => 64
def m1 : WMem := fun a => if a = 64 then 7 else if a = 72 then 42 else 0

theorem layout1 : Layout σ1 lay1 where
  wf := wf1
  fits := fun p n h => by obtain ⟨rfl, rfl⟩ := hR_some h; decide
  disj := fun p q n m hp hq hne => by
    obtain ⟨rfl, -⟩ := hR_some hp; obtain ⟨rfl, -⟩ := hR_some hq; exact absurd rfl hne
  cells := fun p n h i hi => by
    obtain ⟨rfl, rfl⟩ := hR_some h
    rcases i with _ | _ | i
    · exact ⟨7, by simp [hH], by decide⟩
    · exact ⟨42, by simp [hH], by decide⟩
    · omega

theorem memrel1 : MemRel lay1 σ1 m1 := fun p n h i hi v hv => by
  obtain ⟨rfl, rfl⟩ := hR_some h
  rcases i with _ | _ | i
  · simp [hH] at hv; subst hv; decide
  · simp [hH] at hv; subst hv; decide
  · omega

/-! ## The program and its premises. -/
def c0 : Atom₂ := .const (.cap 0)

/-- Q = let v ← load(c, 1) in let c' ← store(c, 0, v) in ret c'. -/
def Q : Tm₂ := .letOp .load [.var 0, i 1] tint (.letOp .store [.var 1, i 0, .var 0] tcap (.ret (.var 0)))

theorem Q_typed : HasType₂ [tcap] [true] Q tcap :=
  .load rfl rfl .int (.store rfl rfl .int (.var rfl rfl)
    (.retCap rfl ⟨rfl, fun m hm => by rcases m with _ | _ | _ | m <;> simp_all [List.set]⟩))

theorem good1 : Good [c0] := by
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  exact ⟨rfl, rfl, rfl⟩

def ρw1 : List W := [lay1 0, BitVec.ofNat 64 2]

theorem env1 : EnvRel (lower2T [tcap] Q []).2 lay1 σ1 [tcap] ([c0].map valOf) ρw1 :=
  .cons (.cap (by simp [hR])) .nil

/-! ## The three runs, decided by evaluation; final states read out. -/
theorem hI1 : IRN 3 (.run (lowerT (instL 0 [c0] Q)) [] [], σ1)
    (.done (.const (.cap 0)), ((irOpt 3 (.run (lowerT (instL 0 [c0] Q)) [] [], σ1)).getD (.run (lowerT (instL 0 [c0] Q)) [] [], σ1)).2) :=
  irOpt_get 3 _ _ rfl

theorem hI2 : IRN 3 (.run (lowerT Q) ([c0].map valOf) [], σ1)
    (.done (.const (.cap 0)), ((irOpt 3 (.run (lowerT Q) ([c0].map valOf) [], σ1)).getD (.run (lowerT Q) ([c0].map valOf) [], σ1)).2) :=
  irOpt_get 3 _ _ rfl

theorem hW : WN (lower2T [tcap] Q []).2 3 (.run (lower2T [tcap] Q []).1 ρw1 [], m1)
    (.done ρw1, ((wOpt (lower2T [tcap] Q []).2 3 (.run (lower2T [tcap] Q []).1 ρw1 [], m1)).getD
      (.run (lower2T [tcap] Q []).1 ρw1 [], m1)).2) :=
  wOpt_get _ 3 _ _ rfl

theorem hin : InRangeRun (.run (lowerT Q) ([c0].map valOf) [], σ1) := inRangeRun_of_check _ 4 (by decide) (by decide)

/-- **s1_converse at a live region:** Q at the capability, closed by instL, from σ1. -/
def wS1 := s1_converse (instL 0 [c0] Q) (by decide) σ1 hI1

/-- **compile_converse at a live region:** every premise at σ1, lay1, m1; the region read and written by the run. -/
def wCC := compile_converse (lay := lay1) (σ := σ1) (m := m1) [tcap] [true] Q tcap [c0] ρw1 Q_typed (by decide) (by decide)
  (by decide) rfl good1 (by decide) env1 layout1 memrel1 hW

/-- **s2_refines_noovf at a live region:** every premise, then applied to Q's own IR run. -/
def wNO := s2_refines_noovf (lay := lay1) (σ := σ1) (m := m1) [tcap] [true] Q tcap ([c0].map valOf) ρw1 Q_typed (by decide)
  (by decide) (by decide) (by decide) env1 layout1 memrel1 hin

def wNO1 := wNO 3 _ _ hI2

end VIRC.W688

#print axioms VIRC.W688.wS1
#print axioms VIRC.W688.wCC
#print axioms VIRC.W688.wNO
#print axioms VIRC.W688.wNO1
