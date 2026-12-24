/-
  row 1082, object 1 without a type (PREDICTIONS-CARES-FAULT): SmallRoom.lean's `small_faults` for a closed term whose lowered code names no `alloc` and no `free`. Names no program.
  SmallRoom.lean takes "no `alloc` and no `free` is reached" from the typing, through the compiler's own simulation. That asks for a layout: every cell of the large store in the range of a machine word, every region below 2^60. None of it matters here: whether a code names `alloc` is seen by reading it.
  - `afT`: the reading, a Boolean over the first language, so that the kernel evaluates it on a program.
  - `eval_af`, `step_af`, `run_af`: a step makes no `alloc` and no `free` where there was none.
  - `small_faults_closed`: the lemma, with the two stores as its only premises beside the run.
-/
import Brownfield.SmallRoom

namespace Brownfield.SMR
open VIRC VIRL1 VIRL2

/-! ## 1. The reading -/

def afO : VIRL2.Op → Bool
  | .alloc => false
  | .free => false
  | _ => true

mutual
/-- An operand that names no `alloc` and no `free`, in the functions that it holds. -/
def afA : Opd → Bool
  | .var _ => true
  | .const _ => true
  | .prim _ os => afL os
  | .code _ b => afT b
  | .pair a b => afA a && afA b
  | .fst a => afA a
  | .snd a => afA a
  | .inl a => afA a
  | .inr a => afA a
def afL : List Opd → Bool
  | [] => true
  | o :: os => afA o && afL os
/-- A code that names no `alloc` and no `free`, anywhere. -/
def afT : Code → Bool
  | .ret o => afA o
  | .letE c₁ c₂ => afT c₁ && afT c₂
  | .letOp op os k => afO op && (afL os && afT k)
  | .app f x => afA f && afA x
  | .ite o c₁ c₂ => afA o && (afT c₁ && afT c₂)
  | .case o c₁ c₂ => afA o && (afT c₁ && afT c₂)
end

def afV : VIRC.Val → Bool
  | .const _ => true
  | .code _ b => afT b
  | .pair a b => afV a && afV b
  | .inl v => afV v
  | .inr v => afV v
  | .junk => true

/-- The same of a state: its code, its environment, and every frame. -/
def afS : St → Prop
  | .run c ρ k => afT c = true ∧ (∀ v ∈ ρ, afV v = true) ∧ ∀ f ∈ k, afT f.1 = true ∧ ∀ v ∈ f.2, afV v = true
  | .done _ => True

/-! ## 2. A step keeps it -/

theorem cons_af {v : VIRC.Val} {ρ : List VIRC.Val} (hv : afV v = true) (hρ : ∀ w ∈ ρ, afV w = true) : ∀ w ∈ v :: ρ, afV w = true := by
  intro w hw
  rcases List.mem_cons.1 hw with e | hw
  · rw [e]; exact hv
  · exact hρ w hw

theorem nil_af : ∀ w ∈ ([] : List VIRC.Val), afV w = true := by
  intro w hw
  cases hw

theorem eval_af {ρ : List VIRC.Val} (hρ : ∀ v ∈ ρ, afV v = true) :
    ∀ (o : Opd) {v : VIRC.Val}, afA o = true → Opd.eval ρ o = some v → afV v = true
  | .var n, v, _, h => by
    simp only [Opd.eval] at h
    exact hρ v (List.mem_of_getElem? h)
  | .const c, v, _, h => by
    simp only [Opd.eval, Option.some.injEq] at h
    subst h
    simp only [afV]
  | .prim p os, v, _, h => by
    simp only [Opd.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ws, -, cs, -, c, -, rfl⟩ := h
    simp only [afV]
  | .code b c, v, ho, h => by
    simp only [Opd.eval, Option.some.injEq] at h
    subst h
    simpa only [afA, afV] using ho
  | .pair a b, v, ho, h => by
    simp only [afA, Bool.and_eq_true] at ho
    simp only [Opd.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [afV, Bool.and_eq_true]
    exact ⟨eval_af hρ a ho.1 hx, eval_af hρ b ho.2 hy⟩
  | .fst o, v, ho, h => by
    simp only [afA] at ho
    simp only [Opd.eval, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hv := eval_af hρ o ho hx
    cases x with
    | pair a b =>
      have e : a = v := Option.some.inj h
      simp only [afV, Bool.and_eq_true] at hv
      rw [← e]
      exact hv.1
    | _ => simp at h
  | .snd o, v, ho, h => by
    simp only [afA] at ho
    simp only [Opd.eval, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hv := eval_af hρ o ho hx
    cases x with
    | pair a b =>
      have e : b = v := Option.some.inj h
      simp only [afV, Bool.and_eq_true] at hv
      rw [← e]
      exact hv.2
    | _ => simp at h
  | .inl o, v, ho, h => by
    simp only [afA] at ho
    simp only [Opd.eval, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [afV]
    exact eval_af hρ o ho hx
  | .inr o, v, ho, h => by
    simp only [afA] at ho
    simp only [Opd.eval, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [afV]
    exact eval_af hρ o ho hx

theorem step_af {I I' : St × Store} (h : stepIR I = some I') (hs : afS I.1) : afS I'.1 := by
  obtain ⟨s, σ⟩ := I
  cases s with
  | done v => simp [stepIR] at h
  | run c ρ k =>
    obtain ⟨hc, hρ, hk⟩ := hs
    cases c with
    | ret o =>
      simp only [afT] at hc
      cases k with
      | nil =>
        simp only [stepIR, Option.map_eq_some_iff] at h
        obtain ⟨v, -, rfl⟩ := h
        exact True.intro
      | cons fr k =>
        simp only [stepIR, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        have hf := hk fr (by simp)
        exact ⟨hf.1, cons_af (eval_af hρ o hc hv) hf.2, fun f hf' => hk f (List.mem_cons_of_mem _ hf')⟩
    | letE c₁ c₂ =>
      simp only [afT, Bool.and_eq_true] at hc
      simp only [stepIR, Option.some.injEq] at h
      subst h
      refine ⟨hc.1, hρ, fun f hf => ?_⟩
      rcases List.mem_cons.1 hf with e | hf
      · rw [e]
        exact ⟨hc.2, hρ⟩
      · exact hk f hf
    | letOp op os c' =>
      simp only [afT, Bool.and_eq_true] at hc
      simp only [stepIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ws, -, r, hr, rfl⟩ := h
      simp only [opIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨cs, -, r', -, rfl⟩ := hr
      obtain ⟨x, σx⟩ := r'
      exact ⟨hc.2.2, cons_af (by cases x <;> rfl) hρ, hk⟩
    | app f x =>
      simp only [afT, Bool.and_eq_true] at hc
      simp only [stepIR] at h
      split at h
      · rename_i b v h₁ h₂
        simp only [Option.some.injEq] at h
        subst h
        have hb := eval_af hρ f hc.1 h₁
        exact ⟨by simpa only [afV] using hb, cons_af (eval_af hρ x hc.2 h₂) nil_af, hk⟩
      · rename_i b v h₁ h₂
        simp only [Option.some.injEq] at h
        subst h
        have hb := eval_af hρ f hc.1 h₁
        exact ⟨by simpa only [afV] using hb, cons_af (eval_af hρ x hc.2 h₂) (cons_af hb nil_af), hk⟩
      · simp at h
    | ite o c₁ c₂ =>
      simp only [afT, Bool.and_eq_true] at hc
      simp only [stepIR] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨hc.2.1, hρ, hk⟩
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨hc.2.2, hρ, hk⟩
      · simp at h
    | case o c₁ c₂ =>
      simp only [afT, Bool.and_eq_true] at hc
      simp only [stepIR] at h
      split at h
      · rename_i v h₁
        simp only [Option.some.injEq] at h
        subst h
        have hv := eval_af hρ o hc.1 h₁
        exact ⟨hc.2.1, cons_af (by simpa only [afV] using hv) hρ, hk⟩
      · rename_i v h₁
        simp only [Option.some.injEq] at h
        subst h
        have hv := eval_af hρ o hc.1 h₁
        exact ⟨hc.2.2, cons_af (by simpa only [afV] using hv) hρ, hk⟩
      · simp at h

theorem run_af {n : Nat} {I t : St × Store} (h : IRN n I t) : afS I.1 → afS t.1 := by
  induction h with
  | refl s => exact id
  | step hst _ ih => exact fun hs => ih (step_af hst hs)

theorem noAF_of {c : Code} {ρ : List VIRC.Val} {k : List VIRC.Frame} (h : afS (.run c ρ k)) : S3.NoAF c := by
  cases c with
  | letOp op os c' =>
    have h₁ := h.1
    simp only [afT, Bool.and_eq_true] at h₁
    cases op with
    | alloc => exact absurd h₁.1 (by decide)
    | free => exact absurd h₁.1 (by decide)
    | _ => exact True.intro
  | _ => exact True.intro

/-! ## 3. The lemma -/

/-- **A program that needs the room faults without it, and no typing is asked.** e is closed, the compiler's fragment takes it, and its code names no `alloc` and no `free`. Its run at the large store τ returns, and a cell that lies beyond the small regions has changed. Then from any store υ under τ, whatever else υ holds, a run of e faults, with υ's regions, and with every cell beyond as it was. -/
theorem small_faults_closed {e : Tm₂} (hok : Fragment.ok e = true) (haf : afT (lowerT e) = true) {υ τ τ' : Store} (hs : Under υ τ)
    {a w : Atom₂} (hrun : Steps₂ (e, τ) (.ret a, τ')) (hev : Atom.eval a = some w)
    {x : Int} (hx : Beyond υ τ x) (hne : τ'.H.lookup x ≠ τ.H.lookup x) :
    ∃ S, Steps₂ (e, υ) S ∧ Faults S ∧ S.2.R = υ.R ∧ ∀ b, Beyond υ τ b → S.2.H.lookup b = υ.H.lookup b := by
  obtain ⟨n, hn⟩ := SrcN.of_steps hrun
  obtain ⟨j, I, -, hI, hmI⟩ := sim_n hn (match_init e hok τ)
  have hlast : stepIR I = some (.done (valOf w), τ') := match_ret hmI rfl hev
  have hdone := IRN.trans hI (.step hlast (.refl _))
  have h0 : afS (.run (lowerT e) [] []) := ⟨haf, nil_af, fun f hf => by cases hf⟩
  obtain ⟨i, c, ρ, k, υ', hi, hst, hnr, hR, hH⟩ := small_stuck hdone hs (fun m c ρ k τ₁ h => noAF_of (run_af h h0)) hx hne
  obtain ⟨S, hS, hF, e₂⟩ := faults_of_stuck (match_init e hok υ) hi hst hnr
  refine ⟨S, hS, hF, ?_, ?_⟩
  · rw [e₂]
    exact hR
  · rw [e₂]
    exact hH

end Brownfield.SMR

#print axioms Brownfield.SMR.eval_af
#print axioms Brownfield.SMR.step_af
#print axioms Brownfield.SMR.small_faults_closed
