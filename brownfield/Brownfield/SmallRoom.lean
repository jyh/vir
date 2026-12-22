/-
  row 1082, object 1 (PREDICTIONS-CARES-FAULT): A PROGRAM THAT NEEDS THE ROOM FAULTS WITHOUT IT. Names no program.
  Two stores, the small one and the large one. Every region that the large one has, the small one has at the same place, perhaps shorter, and on the part that the small one has the cells agree (`Under`). The small store may hold any other regions: the large one need not know them.
  If the run in the LARGE store returns and has changed a cell that lies outside of the small regions (`Beyond`), then the run in the SMALL store faults (`small_faults`).
  Why: `alloc` and `free` apart, one step of the first language looks at a region through `load` and `store` alone, and these ask only whether the index is inside. So the two runs go step by step together until the small one is refused an access. Were it never refused, no store would have touched the cell.
  - Part 1: `load` and `store`, given a region.
  - Part 2: `op_under`, `step_under`: one step. Part 3: `run_under`: a run. Part 4: `small_stuck`, in the first language.
  - Part 5: `faults_of_stuck`: a run of the first language that is stuck, back in the source (the second half of CheckedEnd.lean's `fault_transfer`).
  - Part 6: `noAF_run`: no `alloc` and no `free` is reached, from the typing; `small_faults`.
  What it does NOT say: which access is refused, or where.
-/
import Brownfield.S2B.CheckedEnd

namespace Brownfield.SMR
open VIRC VIRL1 VIRL2

/-! ## 1. `load` and `store`, given a region -/

theorem load_in {σ : Store} {p i v : Int} {n : Nat} (hR : σ.R.lookup p = some n) (h0 : 0 ≤ i) (hi : i < (n : Int))
    (hv : σ.H.lookup (p + i) = some v) : Store.load p i σ = some v := by
  unfold Store.load
  rw [hR]
  exact (if_pos (show 0 ≤ i ∧ i < (n : Int) from ⟨h0, hi⟩)).trans hv

theorem load_out {σ : Store} {p i : Int} {n : Nat} (hR : σ.R.lookup p = some n) (hi : ¬ i < (n : Int)) : Store.load p i σ = none := by
  unfold Store.load
  rw [hR]
  exact if_neg fun h : 0 ≤ i ∧ i < (n : Int) => hi h.2

theorem load_inv {σ : Store} {p i v : Int} (h : Store.load p i σ = some v) :
    ∃ n : Nat, σ.R.lookup p = some n ∧ 0 ≤ i ∧ i < (n : Int) ∧ σ.H.lookup (p + i) = some v := by
  unfold Store.load at h
  split at h
  · rename_i n hR
    split at h
    · rename_i hc
      exact ⟨n, hR, hc.1, hc.2, h⟩
    · cases h
  · cases h

theorem store_in {σ : Store} {p i : Int} {n : Nat} (v : Int) (hR : σ.R.lookup p = some n) (h0 : 0 ≤ i) (hi : i < (n : Int)) :
    Store.store p i v σ = some ⟨σ.H.insert (p + i) v, σ.R⟩ := by
  unfold Store.store
  rw [hR]
  exact if_pos (show 0 ≤ i ∧ i < (n : Int) from ⟨h0, hi⟩)

theorem store_out {σ : Store} {p i : Int} {n : Nat} (v : Int) (hR : σ.R.lookup p = some n) (hi : ¬ i < (n : Int)) :
    Store.store p i v σ = none := by
  unfold Store.store
  rw [hR]
  exact if_neg fun h : 0 ≤ i ∧ i < (n : Int) => hi h.2

theorem store_inv {σ σ' : Store} {p i v : Int} (h : Store.store p i v σ = some σ') :
    ∃ n : Nat, σ.R.lookup p = some n ∧ 0 ≤ i ∧ i < (n : Int) ∧ σ' = ⟨σ.H.insert (p + i) v, σ.R⟩ := by
  unfold Store.store at h
  split at h
  · rename_i n hR
    split at h
    · rename_i hc
      exact ⟨n, hR, hc.1, hc.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- What an operation that is neither `alloc` nor `free` does when it takes a step. -/
theorem op_inv {o : VIRL2.Op} {cs : List Atom₂} {σ : Store} {r : Atom₂ × Store} (ha : o ≠ .alloc) (hf : o ≠ .free)
    (h : opStep o cs σ = some r) :
    (∃ p i v, o = .load ∧ cs = [.const (.cap p), .const (.int i)] ∧ Store.load p i σ = some v ∧ r = (.const (.int v), σ)) ∨
    (∃ p i v σ', o = .store ∧ cs = [.const (.cap p), .const (.int i), .const (.int v)] ∧ Store.store p i v σ = some σ' ∧ r = (.const (.cap p), σ')) ∨
    (∃ q c, o = .m q ∧ (VIRL1.constsOf cs).bind q.apply = some c ∧ r = (.const c, σ)) := by
  unfold opStep at h
  split at h
  · exact absurd rfl ha
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact .inl ⟨_, _, v, rfl, rfl, hv, rfl⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨σ', hv, rfl⟩ := h
    exact .inr (.inl ⟨_, _, _, σ', rfl, rfl, hv, rfl⟩)
  · exact absurd rfl hf
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact .inr (.inr ⟨_, c, rfl, hc, rfl⟩)
  · cases h

/-! ## 2. One step -/

/-- The small store υ under the large store τ: a region of τ is a region of υ, and the cells agree on the part that υ has. -/
def Under (υ τ : Store) : Prop :=
  ∀ (p : Int) (n' : Nat), τ.R.lookup p = some n' → ∃ n : Nat, υ.R.lookup p = some n ∧
    ∀ i : Int, 0 ≤ i → i < (n : Int) → ∃ v, υ.H.lookup (p + i) = some v ∧ τ.H.lookup (p + i) = some v

/-- The cell a lies outside of every region of τ, as υ has it. -/
def Beyond (υ τ : Store) (a : Int) : Prop :=
  ∀ (p : Int) (n' n : Nat), τ.R.lookup p = some n' → υ.R.lookup p = some n → ¬ (p ≤ a ∧ a < p + (n : Int))

/-- What two steps, or two runs, leave: the small store under the large one, both with their regions, and every cell beyond as it was, on both sides. -/
def Kept (υ τ υ' τ' : Store) : Prop :=
  Under υ' τ' ∧ υ'.R = υ.R ∧ τ'.R = τ.R ∧ ∀ a, Beyond υ τ a → τ'.H.lookup a = τ.H.lookup a ∧ υ'.H.lookup a = υ.H.lookup a

theorem Kept.refl {υ τ : Store} (h : Under υ τ) : Kept υ τ υ τ := ⟨h, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Kept.trans {υ τ υ₁ τ₁ υ₂ τ₂ : Store} (h₁ : Kept υ τ υ₁ τ₁) (h₂ : Kept υ₁ τ₁ υ₂ τ₂) : Kept υ τ υ₂ τ₂ := by
  obtain ⟨-, hυ, hτ, hc⟩ := h₁
  obtain ⟨hu, hυ', hτ', hc'⟩ := h₂
  refine ⟨hu, hυ'.trans hυ, hτ'.trans hτ, fun a ha => ?_⟩
  have hb : Beyond υ₁ τ₁ a := by
    intro p n' n hp hn
    rw [hτ] at hp
    rw [hυ] at hn
    exact ha p n' n hp hn
  exact ⟨(hc' a hb).1.trans (hc a ha).1, (hc' a hb).2.trans (hc a ha).2⟩

/-- One operation: the small store refuses it, or both take the same step. -/
theorem op_under {o : VIRL2.Op} {cs : List Atom₂} {υ τ : Store} {r : Atom₂ × Store} (ha : o ≠ .alloc) (hf : o ≠ .free) (hs : Under υ τ)
    (h : opStep o cs τ = some r) : opStep o cs υ = none ∨ ∃ υ', opStep o cs υ = some (r.1, υ') ∧ Kept υ τ υ' r.2 := by
  rcases op_inv ha hf h with ⟨p, i, v, rfl, rfl, hv, rfl⟩ | ⟨p, i, v, τ', rfl, rfl, hv, rfl⟩ | ⟨q, c, rfl, hc, rfl⟩
  · obtain ⟨n', hR, h0, -, hcell⟩ := load_inv hv
    obtain ⟨n, hn, hag⟩ := hs p n' hR
    by_cases hi : i < (n : Int)
    · obtain ⟨w, hw, hw'⟩ := hag i h0 hi
      have e : w = v := Option.some.inj (hw'.symm.trans hcell)
      rw [e] at hw
      exact .inr ⟨υ, by simp only [opStep, load_in hn h0 hi hw, Option.map_some], Kept.refl hs⟩
    · exact .inl (by simp only [opStep, load_out hn hi, Option.map_none])
  · obtain ⟨n', hR, h0, -, rfl⟩ := store_inv hv
    obtain ⟨n, hn, hag⟩ := hs p n' hR
    by_cases hi : i < (n : Int)
    · refine .inr ⟨⟨υ.H.insert (p + i) v, υ.R⟩, by simp only [opStep, store_in v hn h0 hi, Option.map_some], ?_, rfl, rfl, ?_⟩
      · intro q m' hq
        obtain ⟨m, hm, hag'⟩ := hs q m' hq
        refine ⟨m, hm, fun j hj0 hj => ?_⟩
        by_cases he : q + j = p + i
        · rw [he]
          exact ⟨v, Finmap.lookup_insert _, Finmap.lookup_insert _⟩
        · obtain ⟨w, hw, hw'⟩ := hag' j hj0 hj
          exact ⟨w, (Finmap.lookup_insert_of_ne _ he).trans hw, (Finmap.lookup_insert_of_ne _ he).trans hw'⟩
      · intro a hb
        have hne : a ≠ p + i := by
          intro e
          exact hb p n' n hR hn ⟨by omega, by omega⟩
        exact ⟨Finmap.lookup_insert_of_ne _ hne, Finmap.lookup_insert_of_ne _ hne⟩
    · exact .inl (by simp only [opStep, store_out v hn hi, Option.map_none])
  · exact .inr ⟨υ, by simp only [opStep, hc, Option.map_some], Kept.refl hs⟩

/-- A step that is not an operation does not look at the store. -/
theorem step_ctl {c : Code} {ρ : List VIRC.Val} {k : List VIRC.Frame} (hc : ∀ op os c', c ≠ .letOp op os c') (σ τ : Store) :
    stepIR (.run c ρ k, τ) = (stepIR (.run c ρ k, σ)).map fun I => (I.1, τ) := by
  cases c with
  | letOp op os c' => exact absurd rfl (hc op os c')
  | letE c₁ c₂ => simp only [stepIR, Option.map_some]
  | ret o =>
    cases k with
    | nil => simp only [stepIR]; cases Opd.eval ρ o <;> rfl
    | cons fr k => simp only [stepIR]; cases Opd.eval ρ o <;> rfl
  | app f x =>
    simp only [stepIR]
    cases Opd.eval ρ f with
    | none => cases Opd.eval ρ x <;> rfl
    | some w =>
      cases w with
      | code fx b => cases fx <;> cases Opd.eval ρ x <;> rfl
      | _ => cases Opd.eval ρ x <;> rfl
  | ite o c₁ c₂ =>
    simp only [stepIR]
    cases Opd.eval ρ o with
    | none => rfl
    | some w =>
      cases w with
      | const cc =>
        cases cc with
        | bool b => cases b <;> rfl
        | _ => rfl
      | _ => rfl
  | case o c₁ c₂ =>
    simp only [stepIR]
    cases Opd.eval ρ o with
    | none => rfl
    | some w => cases w <;> rfl

/-- **One step:** where the large store takes one, the small one takes the same step or is refused, and it is refused at an operation. -/
theorem step_under {c : Code} {ρ : List VIRC.Val} {k : List VIRC.Frame} {υ τ : Store} {I : St × Store} (hc : S3.NoAF c) (hs : Under υ τ)
    (h : stepIR (.run c ρ k, τ) = some I) :
    (stepIR (.run c ρ k, υ) = none ∧ ∀ o, c ≠ .ret o) ∨ ∃ υ', stepIR (.run c ρ k, υ) = some (I.1, υ') ∧ Kept υ τ υ' I.2 := by
  by_cases hl : ∃ op os c', c = .letOp op os c'
  · obtain ⟨op, os, c', rfl⟩ := hl
    have ha : op ≠ .alloc := by rintro rfl; exact hc
    have hf : op ≠ .free := by rintro rfl; exact hc
    simp only [stepIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, r, hr, rfl⟩ := h
    simp only [opIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
    obtain ⟨cs, hcs, r', hr', rfl⟩ := hr
    rcases op_under ha hf hs hr' with hn | ⟨υ', hu, hk⟩
    · refine .inl ⟨?_, fun o ho => by cases ho⟩
      simp only [stepIR, hws, Option.bind_some, opIR, hcs, hn, Option.map_none]
    · refine .inr ⟨υ', ?_, hk⟩
      simp only [stepIR, hws, Option.bind_some, opIR, hcs, hu, Option.map_some]
  · have hc' : ∀ op os c', c ≠ .letOp op os c' := fun op os c' e => hl ⟨op, os, c', e⟩
    have h₁ := step_ctl (ρ := ρ) (k := k) hc' τ υ
    have h₂ := step_ctl (ρ := ρ) (k := k) hc' τ τ
    rw [h] at h₁ h₂
    have e : I = (I.1, τ) := Option.some.inj h₂
    have e₂ : I.2 = τ := congrArg Prod.snd e
    refine .inr ⟨υ, h₁, ?_⟩
    rw [e₂]
    exact Kept.refl hs

/-! ## 3. A run -/

/-- **A run:** as long as the large store runs, the small one runs beside it, or it is stuck on the way, at an operation. -/
theorem run_under {n : Nat} {I t : St × Store} (h : IRN n I t) : ∀ {υ : Store}, Under υ I.2 →
    (∀ m c ρ k τ', IRN m I (.run c ρ k, τ') → S3.NoAF c) →
    (∃ m c ρ k υ', IRN m (I.1, υ) (.run c ρ k, υ') ∧ stepIR (.run c ρ k, υ') = none ∧ (∀ o, c ≠ .ret o) ∧
      υ'.R = υ.R ∧ ∀ a, Beyond υ I.2 a → υ'.H.lookup a = υ.H.lookup a) ∨
    (∃ υ', IRN n (I.1, υ) (t.1, υ') ∧ Kept υ I.2 υ' t.2) := by
  induction h with
  | refl s => intro υ hs _; exact .inr ⟨υ, .refl _, Kept.refl hs⟩
  | step hst hrest ih =>
    rename_i n₀ I₀ I₁ t₀
    intro υ hs hN
    obtain ⟨st, τ⟩ := I₀
    cases st with
    | done v => simp [stepIR] at hst
    | run c ρ k =>
      have hs' : Under υ τ := hs
      rcases step_under (hN 0 c ρ k τ (.refl _)) hs' hst with ⟨hn, hr⟩ | ⟨υ₁, hu, hk⟩
      · exact .inl ⟨0, c, ρ, k, υ, .refl _, hn, hr, rfl, fun _ _ => rfl⟩
      · have hN' : ∀ m c ρ k τ', IRN m I₁ (.run c ρ k, τ') → S3.NoAF c := fun m c' ρ' k' τ' hm => hN (m + 1) c' ρ' k' τ' (.step hst hm)
        rcases ih hk.1 hN' with ⟨m, c', ρ', k', υ', hm, hn, hr, hR, hH⟩ | ⟨υ', hm, hk'⟩
        · refine .inl ⟨m + 1, c', ρ', k', υ', .step hu hm, hn, hr, hR.trans hk.2.1, fun a ha => ?_⟩
          have hb : Beyond υ₁ I₁.2 a := by
            intro p n' n hp hn'
            rw [hk.2.2.1] at hp
            rw [hk.2.1] at hn'
            exact ha p n' n hp hn'
          exact (hH a hb).trans (hk.2.2.2 a ha).2
        · exact .inr ⟨υ', .step hu hm, hk.trans hk'⟩

/-! ## 4. The small store is refused -/

/-- **The run in the small store gets stuck,** at an operation, with its regions and every cell beyond as they were: for a run in the large store that finishes and has changed a cell beyond. -/
theorem small_stuck {s : St} {υ τ τ' : Store} {n : Nat} {v : VIRC.Val} (h : IRN n (s, τ) (.done v, τ')) (hs : Under υ τ)
    (hN : ∀ m c ρ k τ', IRN m (s, τ) (.run c ρ k, τ') → S3.NoAF c) {a : Int} (ha : Beyond υ τ a) (hne : τ'.H.lookup a ≠ τ.H.lookup a) :
    ∃ m c ρ k υ', IRN m (s, υ) (.run c ρ k, υ') ∧ stepIR (.run c ρ k, υ') = none ∧ (∀ o, c ≠ .ret o) ∧
      υ'.R = υ.R ∧ ∀ b, Beyond υ τ b → υ'.H.lookup b = υ.H.lookup b := by
  rcases run_under h hs hN with h₁ | ⟨υ', -, -, -, -, hc⟩
  · exact h₁
  · exact absurd (hc a ha).1 hne

/-! ## 5. Back to the source -/

/-- A run of the first language that is stuck, and not at a bare `ret`, is a run of the source that faults, at the same store. -/
theorem faults_of_stuck {I : St × Store} {S₀ : Config} (hm₀ : Match I S₀) {n : Nat} {c : Code} {ρ : List VIRC.Val} {k : List VIRC.Frame} {σ' : Store}
    (hR : IRN n I (.run c ρ k, σ')) (hst : stepIR (.run c ρ k, σ') = none) (hnr : ∀ o, c ≠ .ret o) :
    ∃ S, Steps₂ S₀ S ∧ Faults S ∧ S.2 = σ' := by
  rcases src_classify S₀ (n + 1) with ⟨c', hc'⟩ | ⟨j, c', -, hc', hns⟩
  · obtain ⟨m', I', hle, hI', -⟩ := sim_n hc' hm₀
    have := (IRN.det_stuck hR hst hI').1
    omega
  · obtain ⟨m', I', -, hI', hm'⟩ := sim_n hc' hm₀
    by_cases hterm : c'.1.IsTerminal
    · exfalso
      obtain ⟨tm, σc⟩ := c'
      cases tm
      case ret a =>
        cases hv : Atom.eval a with
        | some w =>
          have hd := match_ret hm' (a := a) rfl hv
          obtain ⟨-, hr⟩ := IRN.det_stuck hR hst (IRN.trans hI' (.step hd (.refl _)))
          have := Brownfield.IRN.from_done hr
          cases this
        | none =>
          obtain ⟨o, ρ', σ'', rfl, hst'⟩ := Brownfield.CHK.match_ret_at hm' rfl hv
          have := Brownfield.CHK.stuck_eq hR hst hI' hst'
          cases this
          exact hnr o rfl
      all_goals simp [Tm.IsTerminal] at hterm
    · have hf' : Faults c' := ⟨hterm, hns⟩
      obtain ⟨n'', c₂, ρ₂, k₂, h'', hst₂, -⟩ := Brownfield.CHK.match_fault_at hm' hf'
      have := Brownfield.CHK.stuck_eq hR hst (IRN.trans hI' h'') hst₂
      exact ⟨c', SrcN.to_steps hc', hf', (congrArg Prod.snd this).symm⟩

/-! ## 6. A typed term -/

/-- The start of a term with its arguments, at any store (the first lines of `compile_noovf`). -/
theorem match_start (e : Tm₂) (vs : List Atom₂) (n : Nat) (hw : Tm.wfB n e = true) (hf : Tm.fnOk e = true) (hlen : vs.length = n) (hg : Good vs)
    (σ : Store) : Match (.run (lowerT e) (vs.map valOf) [], σ) (instL 0 vs e, σ) := by
  have hr := lowerT_rel e (n := 0 + vs.length) (by rw [hlen]; simpa using hw) hf
  have := TRel.inst vs 0 (env := []) hg.closed (by simp [Closed]) hr
  rw [List.append_nil] at this
  exact Match.mk (k := []) (fs := []) (σ := σ) hg this .nil

/-- A term that the compiler takes reaches no `alloc` and no `free`. -/
theorem noAF_run {lay : Int → W} {τ : Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (ty : Ty₂) (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e ty) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay τ Γ₀ (vs.map valOf) ρw₀) (hl : Layout τ lay) (hm : MemRel lay τ m)
    (hsrc : SrcInRange (instL 0 vs e, τ)) :
    ∀ j c ρ k τ', IRN j (.run (lowerT e) (vs.map valOf) [], τ) (.run c ρ k, τ') → S3.NoAF c := by
  intro j c ρ k τ' h
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e ty (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  have hno := VIRC.B.compile_noovf Γ₀ Δ₀ e ty vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc
  obtain ⟨j', W', hW', r⟩ := VIRC.B.s2_run_R hT h0 h
  rcases r with ⟨-, hrel, -⟩ | ⟨-, hov⟩
  · exact S3.B.noAF_of_srel hrel
  · exact absurd hov (hno _ _ hW')

/-- **A program that needs the room faults without it.** e is a term that the compiler takes, with the premises of its compilation at the LARGE store τ, which holds the program's regions and need hold nothing else. The run at τ returns, and a cell that lies beyond the small regions has changed. Then from any store υ under τ, whatever else υ holds, a run of e faults; it faults with υ's regions, and with every cell beyond as it was. -/
theorem small_faults {lay : Int → W} {υ τ : Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (ty : Ty₂) (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e ty) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay τ Γ₀ (vs.map valOf) ρw₀) (hl : Layout τ lay) (hm : MemRel lay τ m)
    (hsrc : SrcInRange (instL 0 vs e, τ)) (hs : Under υ τ)
    {a w : Atom₂} {τ' : Store} (hrun : Steps₂ (instL 0 vs e, τ) (.ret a, τ')) (hev : Atom.eval a = some w)
    {x : Int} (hx : Beyond υ τ x) (hne : τ'.H.lookup x ≠ τ.H.lookup x) :
    ∃ S, Steps₂ (instL 0 vs e, υ) S ∧ Faults S ∧ S.2.R = υ.R ∧ ∀ b, Beyond υ τ b → S.2.H.lookup b = υ.H.lookup b := by
  obtain ⟨n, hn⟩ := SrcN.of_steps hrun
  obtain ⟨j, I, -, hI, hmI⟩ := sim_n hn (match_start e vs _ hw hf hlen hg τ)
  have hlast : stepIR I = some (.done (valOf w), τ') := match_ret hmI rfl hev
  have hdone := IRN.trans hI (.step hlast (.refl _))
  obtain ⟨i, c, ρ, k, υ', hi, hst, hnr, hR, hH⟩ :=
    small_stuck hdone hs (noAF_run Γ₀ Δ₀ e ty vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc) hx hne
  obtain ⟨S, hS, hF, e₂⟩ := faults_of_stuck (match_start e vs _ hw hf hlen hg υ) hi hst hnr
  refine ⟨S, hS, hF, ?_, ?_⟩
  · rw [e₂]
    exact hR
  · rw [e₂]
    exact hH

end Brownfield.SMR

#print axioms Brownfield.SMR.op_under
#print axioms Brownfield.SMR.run_under
#print axioms Brownfield.SMR.small_stuck
#print axioms Brownfield.SMR.faults_of_stuck
#print axioms Brownfield.SMR.noAF_run
#print axioms Brownfield.SMR.small_faults
