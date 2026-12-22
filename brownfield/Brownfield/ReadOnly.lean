/-
  row 1085, step 1 (PREDICTIONS-CARES-NAME): A PROGRAM THAT IS ONE LOOP, AND THAT BY A READING OF ITS CODE NEVER STORES THROUGH ONE OF ITS POINTERS, LEAVES THAT POINTER'S CELLS AS THEY WERE, in every state that a run of it reaches: it may return, fault or run on. Names no program.
  - Part 1: the shapes of a value, for one capability c₀: `any`; `clean`, it is not c₀; `self`, it is the loop's own function; a pair of two shapes.
  - Part 2: the reading, a Boolean over the first language, so that the kernel evaluates it on a program: `shO` gives an operand a shape from the shapes of the variables, `ck` asks for a `clean` pointer at every store, and at every call for `self` and for an argument of the loop's shape, which is given and not searched. `alloc` and `free` are refused.
  - Part 3: a step keeps the shapes (`Inv`), the regions, and c₀'s cells (`step_ro`); then a run (`run_ro`), a program (`prog_ro`), and a run of the source (`source_ro`).
  The code is read OPEN: its free variables have shapes and no addresses, so the kernel compares no addresses.
  What it does NOT say: anything of a cell that is written, or of a value that comes back. A reading that says no says nothing.
-/
import Brownfield.SmallRoomAF

namespace Brownfield.RDO
open VIRC VIRL1 VIRL2
open Brownfield.SMR (op_inv store_inv match_start)

/-! ## 1. Shapes -/

inductive Sh where
  | any
  | clean
  | self
  | pair (a b : Sh)

/-- The value v has the shape, for the capability c₀ and the loop whose body is B. -/
def Has (B : Code) (c₀ : Int) : Sh → VIRC.Val → Prop
  | .any, _ => True
  | .clean, v => v ≠ .const (.cap c₀)
  | .self, v => v = .code true B
  | .pair a b, v => ∃ x y, v = .pair x y ∧ Has B c₀ a x ∧ Has B c₀ b y

/-- What has the first shape has the second. -/
def fits : Sh → Sh → Bool
  | _, .any => true
  | .clean, .clean => true
  | .self, .self => true
  | .self, .clean => true
  | .pair _ _, .clean => true
  | .pair a b, .pair c d => fits a c && fits b d
  | _, _ => false

theorem no_fit {P : Prop} (h : false = true) : P := absurd h Bool.false_ne_true

theorem fits_sound {B : Code} {c₀ : Int} : ∀ (S T : Sh) {v : VIRC.Val}, fits S T = true → Has B c₀ S v → Has B c₀ T v
  | _, .any, _, _, _ => True.intro
  | .clean, .clean, _, _, h => h
  | .self, .self, _, _, h => h
  | .self, .clean, v, _, h => by
    have e : v = .code true B := h
    show v ≠ .const (.cap c₀)
    rw [e]
    intro e'
    cases e'
  | .pair a b, .clean, v, _, h => by
    obtain ⟨x, y, e, -, -⟩ := h
    show v ≠ .const (.cap c₀)
    rw [e]
    intro e'
    cases e'
  | .pair a b, .pair c d, v, hl, h => by
    have hl' : (fits a c && fits b d) = true := hl
    rw [Bool.and_eq_true] at hl'
    obtain ⟨x, y, e, hx, hy⟩ := h
    exact ⟨x, y, e, fits_sound a c hl'.1 hx, fits_sound b d hl'.2 hy⟩
  | .any, .clean, _, hl, _ => no_fit hl
  | .any, .self, _, hl, _ => no_fit hl
  | .any, .pair _ _, _, hl, _ => no_fit hl
  | .clean, .self, _, hl, _ => no_fit hl
  | .clean, .pair _ _, _, hl, _ => no_fit hl
  | .self, .pair _ _, _, hl, _ => no_fit hl
  | .pair _ _, .self, _, hl, _ => no_fit hl

/-! ## 2. The reading -/

def shC : VIRL2.Const → Sh
  | .cap _ => .any
  | _ => .clean

/-- The shape of an operand under the shapes of the variables. A primitive's result is given none. -/
def shO (Γ : List Sh) : Opd → Sh
  | .var n => Γ.getD n .any
  | .const c => shC c
  | .pair a b => .pair (shO Γ a) (shO Γ b)
  | .fst o => match shO Γ o with
    | .pair a _ => a
    | _ => .any
  | .snd o => match shO Γ o with
    | .pair _ b => b
    | _ => .any
  | _ => .any

def opOk (Γ : List Sh) : VIRL2.Op → List Opd → Bool
  | .alloc, _ => false
  | .free, _ => false
  | .store, [] => false
  | .store, p :: _ => fits (shO Γ p) .clean
  | _, _ => true

/-- What is known of the value of a code: of a bare operand its shape, of any other nothing. -/
def resSh (Γ : List Sh) : Code → Sh
  | .ret o => shO Γ o
  | _ => .any

/-- The reading of a code under the shapes of its variables; L is the shape of the loop's argument. -/
def ck (L : Sh) : List Sh → Code → Bool
  | _, .ret _ => true
  | Γ, .letE c₁ c₂ => ck L Γ c₁ && ck L (resSh Γ c₁ :: Γ) c₂
  | Γ, .letOp op os c => opOk Γ op os && ck L (.any :: Γ) c
  | Γ, .app f x => fits (shO Γ f) .self && fits (shO Γ x) L
  | Γ, .ite _ a b => ck L Γ a && ck L Γ b
  | Γ, .case _ a b => ck L (.any :: Γ) a && ck L (.any :: Γ) b

/-- The reading of a program that calls one loop: its argument has the shape L, and the body keeps it. -/
def ckP (L : Sh) (Γ : List Sh) : Code → Bool
  | .app (.code true b) x => fits (shO Γ x) L && ck L [L, .self] b
  | _ => false

/-! ## 3. A step keeps it -/

/-- Every variable has its shape. -/
def EnvOk (B : Code) (c₀ : Int) (Γ : List Sh) (ρ : List VIRC.Val) : Prop :=
  ∀ (n : Nat) (v : VIRC.Val), ρ[n]? = some v → Has B c₀ (Γ.getD n .any) v

theorem nil_sh {B : Code} {c₀ : Int} : EnvOk B c₀ [] [] := by
  intro n v h
  rw [List.getElem?_nil] at h
  cases h

theorem cons_sh {B : Code} {c₀ : Int} {Γ : List Sh} {ρ : List VIRC.Val} {S : Sh} {v : VIRC.Val} (hρ : EnvOk B c₀ Γ ρ) (hv : Has B c₀ S v) :
    EnvOk B c₀ (S :: Γ) (v :: ρ) := by
  intro n w h
  cases n with
  | zero =>
    rw [List.getElem?_cons_zero] at h
    have e : v = w := Option.some.inj h
    rw [← e]
    exact hv
  | succ n =>
    rw [List.getElem?_cons_succ] at h
    exact hρ n w h

theorem has_self {B : Code} {c₀ : Int} : Has B c₀ .self (.code true B) := by
  show VIRC.Val.code true B = .code true B
  rfl

theorem eval_sh {B : Code} {c₀ : Int} {Γ : List Sh} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ Γ ρ) :
    ∀ (o : Opd) {v : VIRC.Val}, Opd.eval ρ o = some v → Has B c₀ (shO Γ o) v
  | .var n, v, h => by
    simp only [Opd.eval] at h
    exact hρ n v h
  | .const c, v, h => by
    simp only [Opd.eval, Option.some.injEq] at h
    subst h
    cases c with
    | cap p => exact True.intro
    | _ =>
      show VIRC.Val.const _ ≠ VIRC.Val.const (.cap c₀)
      intro e
      cases e
  | .prim _ _, _, _ => True.intro
  | .code _ _, _, _ => True.intro
  | .inl _, _, _ => True.intro
  | .inr _, _, _ => True.intro
  | .pair a b, v, h => by
    simp only [Opd.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    show ∃ x' y', VIRC.Val.pair x y = .pair x' y' ∧ Has B c₀ (shO Γ a) x' ∧ Has B c₀ (shO Γ b) y'
    exact ⟨x, y, rfl, eval_sh hρ a hx, eval_sh hρ b hy⟩
  | .fst o, v, h => by
    simp only [Opd.eval, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hv := eval_sh hρ o hx
    simp only [shO]
    cases hS : shO Γ o with
    | pair a b =>
      rw [hS] at hv
      obtain ⟨p, q, rfl, hp, -⟩ := hv
      have e : p = v := Option.some.inj h
      rw [← e]
      exact hp
    | _ => exact True.intro
  | .snd o, v, h => by
    simp only [Opd.eval, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hv := eval_sh hρ o hx
    simp only [shO]
    cases hS : shO Γ o with
    | pair a b =>
      rw [hS] at hv
      obtain ⟨p, q, rfl, -, hq⟩ := hv
      have e : q = v := Option.some.inj h
      rw [← e]
      exact hq
    | _ => exact True.intro

/-- A frame that takes a value of the shape R. -/
def FOk (B : Code) (c₀ : Int) (L R : Sh) (f : VIRC.Frame) : Prop := ∃ Γ, EnvOk B c₀ Γ f.2 ∧ ck L (R :: Γ) f.1 = true

/-- The frames under a code whose value has the shape R₀: the first takes that shape or any value, the others take any value. -/
def KOk (B : Code) (c₀ : Int) (L R₀ : Sh) : List VIRC.Frame → Prop
  | [] => True
  | f :: k => (∃ R, FOk B c₀ L R f ∧ (R = .any ∨ R = R₀)) ∧ ∀ g ∈ k, FOk B c₀ L .any g

theorem KOk.all {B : Code} {c₀ : Int} {L : Sh} {k : List VIRC.Frame} (h : KOk B c₀ L .any k) : ∀ g ∈ k, FOk B c₀ L .any g := by
  cases k with
  | nil => intro g hg; cases hg
  | cons f k =>
    obtain ⟨⟨R, hf, hR⟩, hk⟩ := h
    have e : R = .any := hR.elim id id
    rw [e] at hf
    intro g hg
    rcases List.mem_cons.1 hg with e' | hg
    · rw [e']; exact hf
    · exact hk g hg

theorem KOk.of_all {B : Code} {c₀ : Int} {L R₀ : Sh} {k : List VIRC.Frame} (h : ∀ g ∈ k, FOk B c₀ L .any g) : KOk B c₀ L R₀ k := by
  cases k with
  | nil => exact True.intro
  | cons f k => exact ⟨⟨.any, h f List.mem_cons_self, .inl rfl⟩, fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

theorem KOk.push {B : Code} {c₀ : Int} {L R : Sh} {f : VIRC.Frame} {k : List VIRC.Frame} (h : KOk B c₀ L .any k) (hf : FOk B c₀ L R f) :
    KOk B c₀ L R (f :: k) := ⟨⟨R, hf, .inr rfl⟩, h.all⟩

/-- A state whose code reads well under the shapes of its variables, and whose frames do. -/
def Inv (B : Code) (c₀ : Int) (L : Sh) : St → Prop
  | .run c ρ k => ∃ Γ, EnvOk B c₀ Γ ρ ∧ ck L Γ c = true ∧ KOk B c₀ L (resSh Γ c) k
  | .done _ => True

/-- No region but c₀'s own has one of the N cells from c₀. -/
def Away (c₀ : Int) (N : Nat) (σ : Store) : Prop :=
  ∀ (p : Int) (m : Nat), σ.R.lookup p = some m → p ≠ c₀ → ∀ a : Int, c₀ ≤ a → a < c₀ + (N : Int) → ¬ (p ≤ a ∧ a < p + (m : Int))

theorem Away.of_R {c₀ : Int} {N : Nat} {σ σ' : Store} (hR : σ'.R = σ.R) (h : Away c₀ N σ) : Away c₀ N σ' := by
  intro p m hp
  rw [hR] at hp
  exact h p m hp

theorem away_wf {c₀ : Int} {N : Nat} {σ : Store} (hw : σ.WF) (hR : σ.R.lookup c₀ = some N) : Away c₀ N σ :=
  fun p m hp hne a h1 h2 h => hw.disj p c₀ m N hp hR hne a h ⟨h1, h2⟩

/-- The first of the values that an operation takes is a constant. -/
theorem head_const {w : VIRC.Val} {ws : List VIRC.Val} {cs : List VIRL2.Const} (h : (w :: ws).mapM Val.asConst = some cs) :
    ∃ c cs', cs = c :: cs' ∧ w = .const c := by
  rw [List.mapM_cons] at h
  cases w with
  | const c =>
    cases hr : ws.mapM Val.asConst with
    | none => simp [Val.asConst, hr] at h
    | some bs =>
      simp [Val.asConst, hr] at h
      exact ⟨c, bs, h.symm, rfl⟩
  | _ => simp [Val.asConst] at h

/-- A store that reads well goes through another capability than c₀. -/
theorem store_clean {B : Code} {c₀ : Int} {Γ : List Sh} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ Γ ρ) {os : List Opd} (ho : opOk Γ .store os = true)
    {ws : List VIRC.Val} (hws : Opd.evalL ρ os = some ws) {cs : List VIRL2.Const} (hcs : ws.mapM Val.asConst = some cs) {p : Int} {l : List Atom₂}
    (hl : cs.map (Atom.const : VIRL2.Const → Atom₂) = .const (.cap p) :: l) : p ≠ c₀ := by
  cases os with
  | nil => exact no_fit ho
  | cons o os =>
    have hcl : fits (shO Γ o) .clean = true := ho
    simp only [Opd.evalL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hws
    obtain ⟨w, hw, ws', -, rfl⟩ := hws
    have hs : w ≠ .const (.cap c₀) := fits_sound (B := B) (c₀ := c₀) _ _ hcl (eval_sh hρ o hw)
    obtain ⟨c, cs', rfl, rfl⟩ := head_const hcs
    rw [List.map_cons] at hl
    injection hl with h1 _
    injection h1 with h2
    intro e
    apply hs
    rw [h2, e]

/-- **One step:** the shapes stay, the regions stay, and the N cells from c₀ stay. -/
theorem step_ro {B : Code} {c₀ : Int} {L : Sh} {N : Nat} (hB : ck L [L, .self] B = true) {I I' : St × Store} (h : stepIR I = some I')
    (hs : Inv B c₀ L I.1) (hw : Away c₀ N I.2) :
    Inv B c₀ L I'.1 ∧ I'.2.R = I.2.R ∧ ∀ a : Int, c₀ ≤ a → a < c₀ + (N : Int) → I'.2.H.lookup a = I.2.H.lookup a := by
  obtain ⟨s, σ⟩ := I
  cases s with
  | done v => simp [stepIR] at h
  | run c ρ k =>
    obtain ⟨Γ, hρ, hc, hk⟩ := hs
    cases c with
    | ret o =>
      cases k with
      | nil =>
        simp only [stepIR, Option.map_eq_some_iff] at h
        obtain ⟨v, -, rfl⟩ := h
        exact ⟨True.intro, rfl, fun _ _ _ => rfl⟩
      | cons fr k =>
        obtain ⟨c', ρ'⟩ := fr
        simp only [stepIR, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        obtain ⟨⟨R, ⟨Γ', hρ', hc'⟩, hR⟩, hall⟩ := hk
        have hvS : Has B c₀ R v := by
          rcases hR with e | e
          · rw [e]; exact True.intro
          · rw [e]; exact eval_sh hρ o hv
        exact ⟨⟨R :: Γ', cons_sh hρ' hvS, hc', KOk.of_all hall⟩, rfl, fun _ _ _ => rfl⟩
    | letE c₁ c₂ =>
      have hk' : KOk B c₀ L .any k := hk
      simp only [ck, Bool.and_eq_true] at hc
      simp only [stepIR, Option.some.injEq] at h
      subst h
      exact ⟨⟨Γ, hρ, hc.1, KOk.push hk' ⟨Γ, hρ, hc.2⟩⟩, rfl, fun _ _ _ => rfl⟩
    | letOp op os c' =>
      have hk' : KOk B c₀ L .any k := hk
      simp only [ck, Bool.and_eq_true] at hc
      have ha : op ≠ .alloc := by
        rintro rfl
        exact no_fit hc.1
      have hf : op ≠ .free := by
        rintro rfl
        exact no_fit hc.1
      have hnew : ∀ w, Inv B c₀ L (.run c' (w :: ρ) k) := fun w => ⟨.any :: Γ, cons_sh hρ True.intro, hc.2, KOk.of_all hk'.all⟩
      simp only [stepIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ws, hws, r, hr, rfl⟩ := h
      simp only [opIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨cs, hcs, r', hr', rfl⟩ := hr
      rcases op_inv ha hf hr' with ⟨p, i, v, -, -, -, rfl⟩ | ⟨p, i, v, σ', hop, hl, hst, rfl⟩ | ⟨q, c, -, -, rfl⟩
      · exact ⟨hnew _, rfl, fun _ _ _ => rfl⟩
      · subst hop
        have hp : p ≠ c₀ := store_clean hρ hc.1 hws hcs hl
        obtain ⟨m, hR, h0, hi, rfl⟩ := store_inv hst
        exact ⟨hnew _, rfl, fun a h1 h2 => Finmap.lookup_insert_of_ne _ fun e => hw p m hR hp a h1 h2 ⟨by omega, by omega⟩⟩
      · exact ⟨hnew _, rfl, fun _ _ _ => rfl⟩
    | app f x =>
      have hk' : KOk B c₀ L .any k := hk
      simp only [ck, Bool.and_eq_true] at hc
      simp only [stepIR] at h
      split at h
      · rename_i b v h₁ h₂
        have hb : VIRC.Val.code false b = .code true B := fits_sound (B := B) (c₀ := c₀) _ _ hc.1 (eval_sh hρ f h₁)
        cases hb
      · rename_i b v h₁ h₂
        have hb : VIRC.Val.code true b = .code true B := fits_sound (B := B) (c₀ := c₀) _ _ hc.1 (eval_sh hρ f h₁)
        have e : b = B := (VIRC.Val.code.inj hb).2
        have hx : Has B c₀ L v := fits_sound _ _ hc.2 (eval_sh hρ x h₂)
        simp only [Option.some.injEq] at h
        subst h
        rw [e]
        exact ⟨⟨[L, .self], cons_sh (cons_sh nil_sh has_self) hx, hB, KOk.of_all hk'.all⟩, rfl, fun _ _ _ => rfl⟩
      · simp at h
    | ite o c₁ c₂ =>
      have hk' : KOk B c₀ L .any k := hk
      simp only [ck, Bool.and_eq_true] at hc
      simp only [stepIR] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨⟨Γ, hρ, hc.1, KOk.of_all hk'.all⟩, rfl, fun _ _ _ => rfl⟩
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨⟨Γ, hρ, hc.2, KOk.of_all hk'.all⟩, rfl, fun _ _ _ => rfl⟩
      · simp at h
    | case o c₁ c₂ =>
      have hk' : KOk B c₀ L .any k := hk
      simp only [ck, Bool.and_eq_true] at hc
      simp only [stepIR] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨⟨.any :: Γ, cons_sh hρ True.intro, hc.1, KOk.of_all hk'.all⟩, rfl, fun _ _ _ => rfl⟩
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨⟨.any :: Γ, cons_sh hρ True.intro, hc.2, KOk.of_all hk'.all⟩, rfl, fun _ _ _ => rfl⟩
      · simp at h

theorem run_ro {B : Code} {c₀ : Int} {L : Sh} {N : Nat} (hB : ck L [L, .self] B = true) {n : Nat} {I t : St × Store} (h : IRN n I t) :
    Inv B c₀ L I.1 → Away c₀ N I.2 →
      Inv B c₀ L t.1 ∧ t.2.R = I.2.R ∧ ∀ a : Int, c₀ ≤ a → a < c₀ + (N : Int) → t.2.H.lookup a = I.2.H.lookup a := by
  induction h with
  | refl s => exact fun hs _ => ⟨hs, rfl, fun _ _ _ => rfl⟩
  | step hst _ ih =>
    intro hs hw
    obtain ⟨h1, h2, h3⟩ := step_ro hB hst hs hw
    obtain ⟨g1, g2, g3⟩ := ih h1 (hw.of_R h2)
    exact ⟨g1, g2.trans h2, fun a ha hb => (g3 a ha hb).trans (h3 a ha hb)⟩

/-! ## 4. A program -/

theorem ckP_inv {L : Sh} {Γ : List Sh} {c : Code} (h : ckP L Γ c = true) :
    ∃ b x, c = .app (.code true b) x ∧ fits (shO Γ x) L = true ∧ ck L [L, .self] b = true := by
  unfold ckP at h
  split at h
  · rename_i b x
    rw [Bool.and_eq_true] at h
    exact ⟨b, x, rfl, h.1, h.2⟩
  · exact no_fit h

/-- **A program of the first language:** in every state that it reaches the regions and the N cells from c₀ are as they were. -/
theorem prog_ro {L : Sh} {Γ : List Sh} {c : Code} (hck : ckP L Γ c = true) {c₀ : Int} {N : Nat} {ρ : List VIRC.Val} (hρ : ∀ B, EnvOk B c₀ Γ ρ)
    {σ : Store} (hw : Away c₀ N σ) {j : Nat} {t : St × Store} (h : IRN j (.run c ρ [], σ) t) :
    t.2.R = σ.R ∧ ∀ a : Int, c₀ ≤ a → a < c₀ + (N : Int) → t.2.H.lookup a = σ.H.lookup a := by
  obtain ⟨b, x, rfl, hx, hb⟩ := ckP_inv hck
  cases h with
  | refl => exact ⟨rfl, fun _ _ _ => rfl⟩
  | step hst hrest =>
    simp only [stepIR] at hst
    split at hst
    · rename_i b' v h₁ h₂
      exact absurd h₁ (by simp [Opd.eval])
    · rename_i b' v h₁ h₂
      have e : b = b' := by simpa [Opd.eval] using h₁
      subst e
      simp only [Option.some.injEq] at hst
      subst hst
      have hI : Inv b c₀ L (.run b [v, .code true b] []) :=
        ⟨[L, .self], cons_sh (cons_sh nil_sh has_self) (fits_sound _ _ hx (eval_sh (hρ b) x h₂)), hb, True.intro⟩
      obtain ⟨-, h2, h3⟩ := run_ro hb hrest hI hw
      exact ⟨h2, h3⟩
    · simp at hst

theorem match_store {I : St × Store} {S : Config} (h : Match I S) : I.2 = S.2 := by
  cases h
  rfl

/-- **A run of the source.** e is a term that the compiler's fragment takes, vs its arguments; its code reads well under shapes that the arguments have, for the capability c₀. Then in every state that a run of e reaches, from any store with sound regions, the regions and c₀'s cells are as they were. -/
theorem source_ro (e : Tm₂) (vs : List Atom₂) (n₀ : Nat) (hw : Tm.wfB n₀ e = true) (hf : Tm.fnOk e = true) (hlen : vs.length = n₀) (hg : Good vs)
    {L : Sh} {Γ : List Sh} (hck : ckP L Γ (lowerT e) = true) {c₀ : Int} {N : Nat} (hΓ : ∀ B, EnvOk B c₀ Γ (vs.map valOf))
    {σ : Store} (hwf : σ.WF) (hR : σ.R.lookup c₀ = some N) :
    ∀ S, Steps₂ (instL 0 vs e, σ) S → S.2.R = σ.R ∧ ∀ i : Nat, i < N → S.2.H.lookup (c₀ + (i : Int)) = σ.H.lookup (c₀ + (i : Int)) := by
  intro S hS
  obtain ⟨n, hn⟩ := SrcN.of_steps hS
  obtain ⟨m, I', -, hI, hm⟩ := sim_n hn (match_start e vs n₀ hw hf hlen hg σ)
  obtain ⟨h2, h3⟩ := prog_ro hck hΓ (away_wf hwf hR) hI
  rw [← match_store hm]
  exact ⟨h2, fun i hi => h3 _ (by omega) (by omega)⟩

end Brownfield.RDO

#print axioms Brownfield.RDO.step_ro
#print axioms Brownfield.RDO.prog_ro
#print axioms Brownfield.RDO.source_ro
