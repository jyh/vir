/-
  row 1094, step 1 (PREDICTIONS-CARES-BEHIND): A RUN DOES NOT LOOK AT WHERE ITS REGIONS LIE. Names no program.
  f is a renaming of pointers. Two stores are twins (`Twin`) if the one has at f p the region that the other has at p, with the same length and the same cells.
  - Part 1: `renO`, `renT`, `renV`, `renS`: a renaming in an operand, a code, a value and a state. No primitive reads a pointer and none gives one, so evaluation goes with the renaming (`eval_ren`).
  - Part 2: `load` and `store` at twins. Part 3: one step (`step_ren`), and a run (`run_ren`). `alloc` and `free` are left out, for `alloc` chooses a place.
  - Part 4: `fault_renamed`: a run of the source that faults, faults at the twin store too, with the arguments renamed, and leaves twins.
  What is asked: f is injective, the regions of each store do not overlap, and the code names no `alloc` and no `free` and has no pointer in its text.
  What it does NOT say: anything of a run that returns, or of an address at the machine.
-/
import Brownfield.SmallRoomAF

namespace Brownfield.REN
open VIRC VIRL1 VIRL2
open Brownfield.SMR (step_ctl match_start afT afV afS nil_af run_af noAF_of)

/-! ## 1. The renaming -/

section
variable (f : Int → Int)

def renC : VIRL2.Const → VIRL2.Const
  | .cap p => .cap (f p)
  | .int n => .int n
  | .bool b => .bool b
  | .unit => .unit
  | .bits w k => .bits w k

mutual
def renO : Opd → Opd
  | .var n => .var n
  | .const c => .const (renC f c)
  | .prim p os => .prim p (renL os)
  | .code b c => .code b (renT c)
  | .pair a b => .pair (renO a) (renO b)
  | .fst a => .fst (renO a)
  | .snd a => .snd (renO a)
  | .inl a => .inl (renO a)
  | .inr a => .inr (renO a)
def renL : List Opd → List Opd
  | [] => []
  | o :: os => renO o :: renL os
def renT : Code → Code
  | .ret o => .ret (renO o)
  | .letE c₁ c₂ => .letE (renT c₁) (renT c₂)
  | .letOp op os k => .letOp op (renL os) (renT k)
  | .app g x => .app (renO g) (renO x)
  | .ite o c₁ c₂ => .ite (renO o) (renT c₁) (renT c₂)
  | .case o c₁ c₂ => .case (renO o) (renT c₁) (renT c₂)
end

def renV : VIRC.Val → VIRC.Val
  | .const c => .const (renC f c)
  | .code b c => .code b (renT f c)
  | .pair a b => .pair (renV a) (renV b)
  | .inl v => .inl (renV v)
  | .inr v => .inr (renV v)
  | .junk => .junk

def renF (fr : VIRC.Frame) : VIRC.Frame := (renT f fr.1, fr.2.map (renV f))

def renS : St → St
  | .run c ρ k => .run (renT f c) (ρ.map (renV f)) (k.map (renF f))
  | .done v => .done (renV f v)

/-! ### Constants: a primitive reads no pointer and gives none -/

theorem toL1_ren (c : VIRL2.Const) : (renC f c).toL1 = c.toL1 := by cases c <;> rfl

theorem toL1s_ren (cs : List VIRL2.Const) : (cs.map (renC f)).mapM VIRL2.Const.toL1 = cs.mapM VIRL2.Const.toL1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.mapM_cons, toL1_ren, ih]

theorem pInterp_ren (p : L1.Prim) (cs : List VIRL2.Const) : pInterp p (cs.map (renC f)) = pInterp p cs := by
  unfold pInterp
  rw [toL1s_ren]

theorem pInterp_fix {p : L1.Prim} {cs : List VIRL2.Const} {c : VIRL2.Const} (h : pInterp p cs = some c) : renC f c = c := by
  unfold pInterp at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨-, -, x, -, rfl⟩ := h
  cases x <;> rfl

theorem asBits_ren (c : VIRL2.Const) (w : Width) : (renC f c).asBits w = c.asBits w := by cases c <;> rfl

theorem mop_ren (q : MOp) (cs : List VIRL2.Const) : q.apply (cs.map (renC f)) = q.apply cs := by
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, r⟩⟩⟩
  · rfl
  · cases q with
    | ofInt w => cases c₁ <;> rfl
    | _ => first | rfl | simp only [List.map_cons, List.map_nil, MOp.apply, asBits_ren]
  · cases q with
    | ofInt w => cases c₁ <;> rfl
    | _ => first | rfl | simp only [List.map_cons, List.map_nil, MOp.apply, asBits_ren]
  · cases q with
    | ofInt w => cases c₁ <;> rfl
    | _ => rfl

theorem mop_fix {q : MOp} {cs : List VIRL2.Const} {c : VIRL2.Const} (h : q.apply cs = some c) : renC f c = c := by
  cases c with
  | cap p =>
    exfalso
    unfold MOp.apply at h
    split at h <;> simp [Option.bind_eq_some_iff] at h
  | _ => rfl

theorem asConst_ren (v : VIRC.Val) : (renV f v).asConst = v.asConst.map (renC f) := by cases v <;> rfl

theorem asConsts_ren (ws : List VIRC.Val) : (ws.map (renV f)).mapM Val.asConst = (ws.mapM Val.asConst).map (List.map (renC f)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mapM_cons, asConst_ren, ih]
    cases w.asConst with
    | none => rfl
    | some c => cases ws.mapM Val.asConst <;> rfl

/-! ### Evaluation -/

mutual
theorem eval_ren (ρ : List VIRC.Val) : ∀ o : Opd, Opd.eval (ρ.map (renV f)) (renO f o) = (Opd.eval ρ o).map (renV f)
  | .var n => by simp only [renO, Opd.eval, List.getElem?_map]
  | .const c => by simp only [renO, Opd.eval, renV, Option.map_some]
  | .prim p os => by
    simp only [renO, Opd.eval]
    rw [evalL_ren ρ os]
    cases Opd.evalL ρ os with
    | none => rfl
    | some ws =>
      simp only [Option.map_some, Option.bind_some]
      rw [asConsts_ren]
      cases ws.mapM Val.asConst with
      | none => rfl
      | some cs =>
        simp only [Option.map_some, Option.bind_some]
        rw [pInterp_ren]
        cases h : pInterp p cs with
        | none => rfl
        | some c => simp only [Option.map_some, renV, pInterp_fix f h]
  | .code b c => by simp only [renO, Opd.eval, renV, Option.map_some]
  | .pair a b => by
    simp only [renO, Opd.eval]
    rw [eval_ren ρ a, eval_ren ρ b]
    cases Opd.eval ρ a <;> cases Opd.eval ρ b <;> rfl
  | .fst a => by
    simp only [renO, Opd.eval]
    rw [eval_ren ρ a]
    cases Opd.eval ρ a with
    | none => rfl
    | some v => cases v <;> rfl
  | .snd a => by
    simp only [renO, Opd.eval]
    rw [eval_ren ρ a]
    cases Opd.eval ρ a with
    | none => rfl
    | some v => cases v <;> rfl
  | .inl a => by
    simp only [renO, Opd.eval]
    rw [eval_ren ρ a]
    cases Opd.eval ρ a <;> rfl
  | .inr a => by
    simp only [renO, Opd.eval]
    rw [eval_ren ρ a]
    cases Opd.eval ρ a <;> rfl
theorem evalL_ren (ρ : List VIRC.Val) : ∀ os : List Opd, Opd.evalL (ρ.map (renV f)) (renL f os) = (Opd.evalL ρ os).map (List.map (renV f))
  | [] => by simp only [renL, Opd.evalL, Option.map_some, List.map_nil]
  | o :: os => by
    simp only [renL, Opd.evalL]
    rw [eval_ren ρ o, evalL_ren ρ os]
    cases Opd.eval ρ o <;> cases Opd.evalL ρ os <;> rfl
end

/-! ## 2. Twins -/

/-- υ has at f p what τ has at p: the same length, and the same cells. -/
structure Twin (υ τ : Store) : Prop where
  reg : ∀ p, υ.R.lookup (f p) = τ.R.lookup p
  cell : ∀ p n, τ.R.lookup p = some n → ∀ i : Int, 0 ≤ i → i < (n : Int) → υ.H.lookup (f p + i) = τ.H.lookup (p + i)

/-- No two regions overlap. -/
def Sep (R : Finmap (fun _ : Int => Nat)) : Prop :=
  ∀ p q n m, R.lookup p = some n → R.lookup q = some m → p ≠ q → ∀ a, Store.InRegion a p n → ¬ Store.InRegion a q m

/-- The cell a lies in no region of σ. -/
def Out (σ : Store) (a : Int) : Prop := ∀ p n, σ.R.lookup p = some n → ¬ Store.InRegion a p n

/-- What a step, or a run, leaves of the store that it began with: the regions, and every cell that is in none. -/
def Same (σ σ' : Store) : Prop := σ'.R = σ.R ∧ ∀ a, Out σ a → σ'.H.lookup a = σ.H.lookup a

variable {f}

theorem Same.refl (σ : Store) : Same σ σ := ⟨rfl, fun _ _ => rfl⟩

theorem Same.trans {σ₁ σ₂ σ₃ : Store} (h₁ : Same σ₁ σ₂) (h₂ : Same σ₂ σ₃) : Same σ₁ σ₃ :=
  ⟨h₂.1.trans h₁.1, fun a ha => (h₂.2 a fun p n hp => ha p n (by rw [← h₁.1]; exact hp)).trans (h₁.2 a ha)⟩

theorem load_twin {υ τ : Store} (hs : Twin f υ τ) (p i : Int) : Store.load (f p) i υ = Store.load p i τ := by
  unfold Store.load
  rw [hs.reg p]
  cases h : τ.R.lookup p with
  | none => rfl
  | some n =>
    by_cases hi : 0 ≤ i ∧ i < (n : Int)
    · simp only [if_pos hi]
      exact hs.cell p n h i hi.1 hi.2
    · simp only [if_neg hi]

/-- A store is refused at both, or done at both, and then the two are twins again. -/
theorem store_twin (hf : Function.Injective f) {υ τ : Store} (hs : Twin f υ τ) (dυ : Sep υ.R) (dτ : Sep τ.R) (p i v : Int) :
    (Store.store p i v τ = none ∧ Store.store (f p) i v υ = none) ∨
    ∃ τ' υ', Store.store p i v τ = some τ' ∧ Store.store (f p) i v υ = some υ' ∧ Twin f υ' τ' ∧ Same τ τ' ∧ Same υ υ' := by
  unfold Store.store
  rw [hs.reg p]
  cases h : τ.R.lookup p with
  | none => exact .inl ⟨rfl, rfl⟩
  | some n =>
    by_cases hi : 0 ≤ i ∧ i < (n : Int)
    · have hυ : υ.R.lookup (f p) = some n := (hs.reg p).trans h
      have in1 : Store.InRegion (p + i) p n := ⟨by omega, by omega⟩
      have in2 : Store.InRegion (f p + i) (f p) n := ⟨by omega, by omega⟩
      simp only [if_pos hi]
      refine .inr ⟨_, _, rfl, rfl, ⟨hs.reg, fun q m hq j h0 hj => ?_⟩, ⟨rfl, fun a ha => ?_⟩, ⟨rfl, fun a ha => ?_⟩⟩
      · by_cases hqp : q = p
        · subst hqp
          by_cases hji : j = i
          · subst hji
            show (Finmap.insert _ v υ.H).lookup _ = (Finmap.insert _ v τ.H).lookup _
            rw [Finmap.lookup_insert, Finmap.lookup_insert]
          · exact (Finmap.lookup_insert_of_ne _ (by omega)).trans ((hs.cell q m hq j h0 hj).trans (Finmap.lookup_insert_of_ne _ (by omega)).symm)
        · have hq' : τ.R.lookup q = some m := hq
          have in3 : Store.InRegion (q + j) q m := ⟨by omega, by omega⟩
          have in4 : Store.InRegion (f q + j) (f q) m := ⟨by omega, by omega⟩
          have n1 : q + j ≠ p + i := fun e => dτ p q n m h hq' (Ne.symm hqp) (p + i) in1 (e ▸ in3)
          have n2 : f q + j ≠ f p + i := fun e => dυ (f p) (f q) n m hυ ((hs.reg q).trans hq') (fun e' => hqp (hf e').symm) (f p + i) in2 (e ▸ in4)
          exact (Finmap.lookup_insert_of_ne _ n2).trans ((hs.cell q m hq' j h0 hj).trans (Finmap.lookup_insert_of_ne _ n1).symm)
      · exact Finmap.lookup_insert_of_ne _ fun e => ha p n h (e ▸ in1)
      · exact Finmap.lookup_insert_of_ne _ fun e => ha (f p) n hυ (e ▸ in2)
    · rw [if_neg hi, if_neg hi]
      exact .inl ⟨rfl, rfl⟩

theorem constsOf_const (cs : List VIRL2.Const) : VIRL1.constsOf (cs.map Atom.const : List Atom₂) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, VIRL1.constsOf, ih, Option.map_some]

/-- **One operation** that is neither `alloc` nor `free`: refused at both, or the same step at both. -/
theorem op_ren (hf : Function.Injective f) {o : VIRL2.Op} (ha : o ≠ .alloc) (hfr : o ≠ .free) (ws : List VIRC.Val) {υ τ : Store} (hs : Twin f υ τ)
    (dυ : Sep υ.R) (dτ : Sep τ.R) :
    (opIR o ws τ = none ∧ opIR o (ws.map (renV f)) υ = none) ∨
    ∃ v τ' υ', opIR o ws τ = some (v, τ') ∧ opIR o (ws.map (renV f)) υ = some (renV f v, υ') ∧ Twin f υ' τ' ∧ Same τ τ' ∧ Same υ υ' := by
  unfold opIR
  rw [asConsts_ren]
  cases ws.mapM Val.asConst with
  | none => exact .inl ⟨rfl, rfl⟩
  | some cs =>
    simp only [Option.map_some, Option.bind_some]
    cases o with
    | alloc => exact absurd rfl ha
    | free => exact absurd rfl hfr
    | m q =>
      have e1 : opStep (.m q) (cs.map Atom.const) τ = (q.apply cs).map fun c => (Atom.const c, τ) :=
        congrArg (fun o : Option (List VIRL2.Const) => (o.bind q.apply).map fun c => ((Atom.const c : Atom₂), τ)) (constsOf_const cs)
      have e2 : opStep (.m q) ((cs.map (renC f)).map Atom.const) υ = (q.apply cs).map fun c => (Atom.const c, υ) :=
        (congrArg (fun o : Option (List VIRL2.Const) => (o.bind q.apply).map fun c => ((Atom.const c : Atom₂), υ)) (constsOf_const (cs.map (renC f)))).trans
          (congrArg (Option.map fun c => ((Atom.const c : Atom₂), υ)) (mop_ren f q cs))
      rw [e1, e2]
      cases h : q.apply cs with
      | none => exact .inl ⟨rfl, rfl⟩
      | some c => exact .inr ⟨.const c, τ, υ, rfl, by simp only [Option.map_some, renV, mop_fix f h], hs, Same.refl _, Same.refl _⟩
    | load =>
      rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, r⟩⟩⟩
      · exact .inl ⟨rfl, rfl⟩
      · cases c₁ <;> exact .inl ⟨rfl, rfl⟩
      · cases c₁ with
        | cap p =>
          cases c₂ with
          | int i =>
            simp only [List.map_cons, List.map_nil, renC, opStep, load_twin hs]
            cases h : Store.load p i τ with
            | none => exact .inl ⟨rfl, rfl⟩
            | some v => exact .inr ⟨.const (.int v), τ, υ, rfl, rfl, hs, Same.refl _, Same.refl _⟩
          | _ => exact .inl ⟨rfl, rfl⟩
        | _ => cases c₂ <;> exact .inl ⟨rfl, rfl⟩
      · cases c₁ <;> cases c₂ <;> exact .inl ⟨rfl, rfl⟩
    | store =>
      rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _ | ⟨c₄, r⟩⟩⟩⟩
      · exact .inl ⟨rfl, rfl⟩
      · cases c₁ <;> exact .inl ⟨rfl, rfl⟩
      · cases c₁ <;> cases c₂ <;> exact .inl ⟨rfl, rfl⟩
      · cases c₁ with
        | cap p =>
          cases c₂ with
          | int i =>
            cases c₃ with
            | int v =>
              simp only [List.map_cons, List.map_nil, renC, opStep]
              rcases store_twin hf hs dυ dτ p i v with ⟨h1, h2⟩ | ⟨τ', υ', h1, h2, ht, s1, s2⟩
              · rw [h1, h2]
                exact .inl ⟨rfl, rfl⟩
              · rw [h1, h2]
                exact .inr ⟨.const (.cap p), τ', υ', rfl, rfl, ht, s1, s2⟩
            | _ => exact .inl ⟨rfl, rfl⟩
          | _ => cases c₃ <;> exact .inl ⟨rfl, rfl⟩
        | _ => cases c₂ <;> cases c₃ <;> exact .inl ⟨rfl, rfl⟩
      · cases c₁ <;> cases c₂ <;> cases c₃ <;> exact .inl ⟨rfl, rfl⟩

/-! ## 3. A step, and a run -/

/-- A step that is not an operation goes with the renaming, whatever the stores hold. -/
theorem ctl_ren {c : Code} (ρ : List VIRC.Val) (k : List VIRC.Frame) (hc : ∀ op os c', c ≠ .letOp op os c') (σ : Store) :
    stepIR (renS f (.run c ρ k), σ) = (stepIR (.run c ρ k, σ)).map fun I => (renS f I.1, I.2) := by
  cases c with
  | letOp op os c' => exact absurd rfl (hc op os c')
  | letE c₁ c₂ => rfl
  | ret o =>
    cases k with
    | nil =>
      simp only [renS, renT, List.map_nil, stepIR]
      rw [eval_ren]
      cases Opd.eval ρ o <;> rfl
    | cons fr k =>
      obtain ⟨c', ρ'⟩ := fr
      simp only [renS, renT, List.map_cons, renF, stepIR]
      rw [eval_ren]
      cases Opd.eval ρ o <;> rfl
  | app g x =>
    simp only [renS, renT, stepIR]
    rw [eval_ren, eval_ren]
    cases Opd.eval ρ g with
    | none => cases Opd.eval ρ x <;> rfl
    | some w =>
      cases w with
      | code fx b => cases fx <;> cases Opd.eval ρ x <;> rfl
      | _ => cases Opd.eval ρ x <;> rfl
  | ite o c₁ c₂ =>
    simp only [renS, renT, stepIR]
    rw [eval_ren]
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
    simp only [renS, renT, stepIR]
    rw [eval_ren]
    cases Opd.eval ρ o with
    | none => rfl
    | some w => cases w <;> rfl

/-- **One step:** refused at both stores, or the same step at both. -/
theorem step_ren (hf : Function.Injective f) {c : Code} {ρ : List VIRC.Val} {k : List VIRC.Frame} {υ τ : Store} (hc : S3.NoAF c) (hs : Twin f υ τ)
    (dυ : Sep υ.R) (dτ : Sep τ.R) :
    (stepIR (.run c ρ k, τ) = none ∧ stepIR (renS f (.run c ρ k), υ) = none) ∨
    ∃ s τ' υ', stepIR (.run c ρ k, τ) = some (s, τ') ∧ stepIR (renS f (.run c ρ k), υ) = some (renS f s, υ') ∧ Twin f υ' τ' ∧ Same τ τ' ∧ Same υ υ' := by
  by_cases hl : ∃ op os c', c = .letOp op os c'
  · obtain ⟨op, os, c', rfl⟩ := hl
    have ha : op ≠ .alloc := by rintro rfl; exact hc
    have hfr : op ≠ .free := by rintro rfl; exact hc
    simp only [renS, renT, stepIR]
    rw [evalL_ren]
    cases Opd.evalL ρ os with
    | none => exact .inl ⟨rfl, rfl⟩
    | some ws =>
      simp only [Option.map_some, Option.bind_some]
      rcases op_ren hf ha hfr ws hs dυ dτ with ⟨h1, h2⟩ | ⟨v, τ', υ', h1, h2, ht, s1, s2⟩
      · rw [h1, h2]
        exact .inl ⟨rfl, rfl⟩
      · rw [h1, h2]
        exact .inr ⟨.run c' (v :: ρ) k, τ', υ', rfl, rfl, ht, s1, s2⟩
  · have hc' : ∀ op os c', c ≠ .letOp op os c' := fun op os c' e => hl ⟨op, os, c', e⟩
    have h₁ := ctl_ren (f := f) ρ k hc' υ
    have h₂ := step_ctl (ρ := ρ) (k := k) hc' τ υ
    have h₃ := step_ctl (ρ := ρ) (k := k) hc' τ τ
    cases h : stepIR (.run c ρ k, τ) with
    | none =>
      rw [h] at h₂
      rw [h₂] at h₁
      exact .inl ⟨rfl, h₁⟩
    | some I =>
      rw [h] at h₂ h₃
      rw [h₂] at h₁
      obtain ⟨s, τ'⟩ := I
      have e : τ' = τ := congrArg Prod.snd (Option.some.inj h₃)
      subst e
      exact .inr ⟨s, τ', υ, rfl, h₁, hs, Same.refl _, Same.refl _⟩

/-- **A run:** the renamed state goes beside it, for as many steps. -/
theorem run_ren (hf : Function.Injective f) {n : Nat} {I t : St × Store} (h : IRN n I t) : ∀ {υ : Store}, Twin f υ I.2 → Sep υ.R → Sep I.2.R → afS I.1 →
    ∃ υ', IRN n (renS f I.1, υ) (renS f t.1, υ') ∧ Twin f υ' t.2 ∧ Same I.2 t.2 ∧ Same υ υ' := by
  induction h with
  | refl s => intro υ hs _ _ _; exact ⟨υ, .refl _, hs, Same.refl _, Same.refl _⟩
  | step hst hrest ih =>
    rename_i n₀ I₀ I₁ t₀
    intro υ hs dυ dτ haf
    obtain ⟨st, τ⟩ := I₀
    cases st with
    | done v => simp [stepIR] at hst
    | run c ρ k =>
      rcases step_ren (ρ := ρ) (k := k) hf (noAF_of haf) hs dυ dτ with ⟨h1, -⟩ | ⟨s, τ', υ₁, h1, h2, ht, s1, s2⟩
      · rw [h1] at hst
        cases hst
      · have e : I₁ = (s, τ') := Option.some.inj (hst.symm.trans h1)
        subst e
        obtain ⟨υ', hr, ht', s1', s2'⟩ := ih ht (by rw [s2.1]; exact dυ) (by rw [s1.1]; exact dτ) (run_af (.step h1 (.refl _)) haf)
        exact ⟨υ', .step h2 hr, ht', s1.trans s1', s2.trans s2'⟩

/-! ## 4. The source -/

/-- SmallRoom.lean's `faults_of_stuck`, with less asked: a bare `ret` may stand there if a frame waits for it. -/
theorem faults_of_stuck' {I : St × Store} {S₀ : Config} (hm₀ : Match I S₀) {n : Nat} {c : Code} {ρ : List VIRC.Val} {k : List VIRC.Frame} {σ' : Store}
    (hR : IRN n I (.run c ρ k, σ')) (hst : stepIR (.run c ρ k, σ') = none) (hnr : ∀ o, c = .ret o → k ≠ []) :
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
          exact hnr o rfl rfl
      all_goals simp [Tm.IsTerminal] at hterm
    · have hf' : Faults c' := ⟨hterm, hns⟩
      obtain ⟨n'', c₂, ρ₂, k₂, h'', hst₂, -⟩ := Brownfield.CHK.match_fault_at hm' hf'
      have := Brownfield.CHK.stuck_eq hR hst (IRN.trans hI' h'') hst₂
      exact ⟨c', SrcN.to_steps hc', hf', (congrArg Prod.snd this).symm⟩

/-- **A run that faults, faults wherever its regions lie.** e names no `alloc` and no `free`, and no pointer stands in its text (`hfix`). If it faults with the arguments vs at τ, then it faults with the renamed arguments vs' at the twin υ, and the two stores that are left are twins; υ keeps its regions, and every cell that lies in none. -/
theorem fault_renamed (hf : Function.Injective f) (e : Tm₂) (vs vs' : List Atom₂) (n₀ : Nat) (hw : Tm.wfB n₀ e = true) (hfn : Tm.fnOk e = true)
    (hlen : vs.length = n₀) (hg : Good vs) (hlen' : vs'.length = n₀) (hg' : Good vs')
    (haf : afT (lowerT e) = true) (hav : ∀ v ∈ vs.map valOf, afV v = true) (hfix : renT f (lowerT e) = lowerT e) (hvs : vs'.map valOf = (vs.map valOf).map (renV f))
    {υ τ : Store} (hs : Twin f υ τ) (dυ : Sep υ.R) (dτ : Sep τ.R) {S : Config} (hS : Steps₂ (instL 0 vs e, τ) S) (hF : Faults S) :
    ∃ S', Steps₂ (instL 0 vs' e, υ) S' ∧ Faults S' ∧ Twin f S'.2 S.2 ∧ Same τ S.2 ∧ Same υ S'.2 := by
  obtain ⟨n, hn⟩ := SrcN.of_steps hS
  obtain ⟨j, I, -, hI, hmI⟩ := sim_n hn (match_start e vs n₀ hw hfn hlen hg τ)
  obtain ⟨i, c, ρ, k, hi, hst, hnr⟩ := Brownfield.CHK.match_fault_at hmI hF
  have h0 : afS (.run (lowerT e) (vs.map valOf) []) := ⟨haf, hav, fun f hf => by cases hf⟩
  have hall := IRN.trans hI hi
  obtain ⟨υ', hr, ht, s1, s2⟩ := run_ren hf hall hs dυ dτ h0
  have e0 : renS f (.run (lowerT e) (vs.map valOf) []) = .run (lowerT e) (vs'.map valOf) [] := by
    simp only [renS, hfix, hvs, List.map_nil]
  have hr' : IRN (j + i) (.run (lowerT e) (vs'.map valOf) [], υ) (renS f (.run c ρ k), υ') := by
    rw [← e0]
    exact hr
  have hst' : stepIR (renS f (.run c ρ k), υ') = none := by
    rcases step_ren (ρ := ρ) (k := k) hf (noAF_of (run_af hall h0)) ht (by rw [s2.1]; exact dυ) (by rw [s1.1]; exact dτ) with ⟨-, h2⟩ | ⟨s, τ', υ₁, h1, -⟩
    · exact h2
    · rw [hst] at h1
      cases h1
  have hnr' : ∀ o, renT f c = .ret o → k.map (renF f) ≠ [] := by
    intro o ho hk
    cases c with
    | ret o' => exact hnr o' rfl (List.map_eq_nil_iff.1 hk)
    | _ => simp only [renT] at ho; cases ho
  obtain ⟨S', hS', hF', e₂⟩ := faults_of_stuck' (match_start e vs' n₀ hw hfn hlen' hg' υ) hr' hst' hnr'
  refine ⟨S', hS', hF', ?_, s1, ?_⟩
  · rw [e₂]
    exact ht
  · rw [e₂]
    exact s2

end

end Brownfield.REN

#print axioms Brownfield.REN.eval_ren
#print axioms Brownfield.REN.step_ren
#print axioms Brownfield.REN.run_ren
#print axioms Brownfield.REN.fault_renamed
