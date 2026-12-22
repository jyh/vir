/-
  row 1095, steps 1 and 2 (PREDICTIONS-CARES-BUFFER): A PROGRAM THAT IS ONE LOOP AND FILLS A BUFFER FROM LEFT TO RIGHT, BY A READING OF ITS CODE, HAS FILLED ALL OF THE BUFFER WITH WHAT THE FULL RUN LEAVES THERE WHEN IT IS REFUSED. Names no program.
  - Part 1: the shapes of a value, for the buffer's capability c₀ and a number b that the state has: ReadOnly.lean's, and three more: `ptr`, it is c₀; `num n`, it is the number n; `idx k`, it is the number b + k.
  - Part 2: the reading, a Boolean over the first language. A test of a known number is decided and the other branch is not read; so the loop's body is read once for each tag that a call hands on (`T`, given), and once for the start, where b is 0 and the number 0 is an index too. Asked is: a store goes through c₀ at `idx 0`; a load does, or goes through another pointer; a call hands on a tag of T and the index as it is, or one more; no call stands under a frame.
  - Part 3: a step keeps the shapes, b does not fall, and the cells of the buffer below b stay (`step_up`, `run_up`).
  - Part 4: an access that a shorter buffer refuses, and a longer one does not, is at an index b not below the shorter one's end (`refused_at`).
  - Part 5: `run_refused`, SmallRoom.lean's `run_under` with the state of the large run at the same step; `small_fills`: at the fault the short buffer holds, cell by cell, what the full run leaves in them.
  What it does NOT say: that the buffer has been written at all below b. A reading that says no says nothing.
-/
import Brownfield.SmallRoomAF

namespace Brownfield.RIS
open VIRC VIRL1 VIRL2
open Brownfield.SMR (Under Beyond Kept op_inv load_inv store_inv load_in store_in step_under step_ctl faults_of_stuck match_start afT afV afS nil_af run_af noAF_of)

/-! ## 1. Shapes -/

inductive Sh where
  | any
  | clean
  | self
  | ptr
  | num (n : Int)
  | idx (k : Int)
  | pair (a b : Sh)

/-- The value v has the shape, for the buffer c₀, the number b, and the loop whose body is B. -/
def Has (B : Code) (c₀ b : Int) : Sh → VIRC.Val → Prop
  | .any, _ => True
  | .clean, v => v ≠ .const (.cap c₀)
  | .self, v => v = .code true B
  | .ptr, v => v = .const (.cap c₀)
  | .num n, v => v = .const (.int n)
  | .idx k, v => v = .const (.int (b + k))
  | .pair s t, v => ∃ x y, v = .pair x y ∧ Has B c₀ b s x ∧ Has B c₀ b t y

/-- What has the first shape at b has the second at b + d; z says that b is 0. -/
def fits (z : Bool) (d : Int) : Sh → Sh → Bool
  | _, .any => true
  | .clean, .clean => true
  | .self, .self => true
  | .ptr, .ptr => true
  | .num m, .num n => decide (m = n)
  | .idx j, .idx k => decide (j = k + d)
  | .num m, .idx k => z && decide (m = k + d)
  | .pair s t, .pair s' t' => fits z d s s' && fits z d t t'
  | _, _ => false

theorem no_fit {P : Prop} (h : false = true) : P := absurd h Bool.false_ne_true

theorem fits_sound {B : Code} {c₀ b : Int} {z : Bool} {d : Int} (hz : z = true → b = 0) :
    ∀ (S T : Sh) {v : VIRC.Val}, fits z d S T = true → Has B c₀ b S v → Has B c₀ (b + d) T v := by
  intro S
  induction S with
  | any => intro T v hf h; cases T <;> first | exact True.intro | exact no_fit hf
  | clean => intro T v hf h; cases T <;> first | exact True.intro | exact h | exact no_fit hf
  | self => intro T v hf h; cases T <;> first | exact True.intro | exact h | exact no_fit hf
  | ptr => intro T v hf h; cases T <;> first | exact True.intro | exact h | exact no_fit hf
  | num m =>
    intro T v hf h
    have h' : v = .const (.int m) := h
    cases T with
    | any => exact True.intro
    | num n =>
      have e : m = n := of_decide_eq_true hf
      show v = .const (.int n)
      rw [h', e]
    | idx k =>
      have hf' : (z && decide (m = k + d)) = true := hf
      rw [Bool.and_eq_true] at hf'
      have e : m = k + d := of_decide_eq_true hf'.2
      have e0 := hz hf'.1
      have e1 : m = b + d + k := by omega
      show v = .const (.int (b + d + k))
      rw [h', e1]
    | _ => exact no_fit hf
  | idx j =>
    intro T v hf h
    have h' : v = .const (.int (b + j)) := h
    cases T with
    | any => exact True.intro
    | idx k =>
      have e : j = k + d := of_decide_eq_true hf
      have e1 : b + j = b + d + k := by omega
      show v = .const (.int (b + d + k))
      rw [h', e1]
    | _ => exact no_fit hf
  | pair s t ihs iht =>
    intro T v hf h
    cases T with
    | any => exact True.intro
    | pair s' t' =>
      have hf' : (fits z d s s' && fits z d t t') = true := hf
      rw [Bool.and_eq_true] at hf'
      obtain ⟨x, y, e, hx, hy⟩ := h
      exact ⟨x, y, e, ihs s' hf'.1 hx, iht t' hf'.2 hy⟩
    | _ => exact no_fit hf

/-! ## 2. The reading -/

def shC : VIRL2.Const → Sh
  | .int n => .num n
  | _ => .any

/-- The two primitives that an index is made with. -/
def shP : L1.Prim → List Sh → Sh
  | .add, [.num a, .num b] => .num (a + b)
  | .add, [.idx a, .num b] => .idx (a + b)
  | .sub, [.num a, .num b] => .num (a - b)
  | .sub, [.idx a, .num b] => .idx (a - b)
  | _, _ => .any

mutual
/-- The shape of an operand under the shapes of the variables. -/
def shO (Γ : List Sh) : Opd → Sh
  | .var n => Γ.getD n .any
  | .const c => shC c
  | .prim p os => shP p (shL Γ os)
  | .pair a b => .pair (shO Γ a) (shO Γ b)
  | .fst o => match shO Γ o with
    | .pair a _ => a
    | _ => .any
  | .snd o => match shO Γ o with
    | .pair _ b => b
    | _ => .any
  | .code _ _ => .any
  | .inl _ => .any
  | .inr _ => .any
termination_by structural o => o
def shL (Γ : List Sh) : List Opd → List Sh
  | [] => []
  | o :: os => shO Γ o :: shL Γ os
termination_by structural os => os
end

/-- The first two of these are the buffer and the index. -/
def atIdx : List Sh → Bool
  | .ptr :: .idx k :: _ => decide (k = 0)
  | _ => false

/-- The first of these is not the buffer. -/
def other : List Sh → Bool
  | .clean :: _ => true
  | _ => false

def opOk (Γ : List Sh) : VIRL2.Op → List Opd → Bool
  | .alloc, _ => false
  | .free, _ => false
  | .store, os => atIdx (shL Γ os)
  | .load, os => atIdx (shL Γ os) || other (shL Γ os)
  | .m _, _ => true

/-- A test whose answer is known: an equation of two known numbers. -/
def decd (Γ : List Sh) : Opd → Option Bool
  | .prim .eq os => match shL Γ os with
    | [.num a, .num b] => some (decide (a = b))
    | _ => none
  | _ => none

/-- What a call hands on: a tag of T in front, and the shape that belongs to the tag, at b or at b + 1. -/
def callOk (T : List Int) (L : Int → Sh) (z : Bool) : Sh → Bool
  | .pair (.num t) s => T.any (fun u => decide (u = t)) && (fits z 0 (.pair (.num t) s) (L t) || fits z 1 (.pair (.num t) s) (L t))
  | _ => false

def bareO : Code → Option Opd
  | .ret o => some o
  | _ => none

/-- The reading of a code under the shapes of its variables; L t is the shape of the loop's argument at the tag t. -/
def ck (T : List Int) (L : Int → Sh) (z : Bool) : List Sh → Code → Bool
  | _, .ret _ => true
  | Γ, .letE c₁ c₂ => match bareO c₁ with
    | some o => ck T L z (shO Γ o :: Γ) c₂
    | none => false
  | Γ, .letOp op os c => opOk Γ op os && ck T L z (.any :: Γ) c
  | Γ, .app f x => fits z 0 (shO Γ f) .self && callOk T L z (shO Γ x)
  | Γ, .ite o a b => match decd Γ o with
    | some true => ck T L z Γ a
    | some false => ck T L z Γ b
    | none => ck T L z Γ a && ck T L z Γ b
  | _, .case _ _ _ => false

/-- The reading of a program that calls one loop: the body at the start, with the argument as it is there, and the body at each tag. -/
def ckP (T : List Int) (L : Int → Sh) (Γ : List Sh) : Code → Bool
  | .app (.code true B) x => ck T L true [shO Γ x, .self] B && T.all fun t => ck T L false [L t, .self] B
  | _ => false

/-! ## 3. A step keeps it -/

/-- Every variable has its shape. -/
def EnvOk (B : Code) (c₀ b : Int) (Γ : List Sh) (ρ : List VIRC.Val) : Prop :=
  ∀ (n : Nat) (v : VIRC.Val), ρ[n]? = some v → Has B c₀ b (Γ.getD n .any) v

theorem nil_sh {B : Code} {c₀ b : Int} : EnvOk B c₀ b [] [] := by
  intro n v h
  rw [List.getElem?_nil] at h
  cases h

theorem cons_sh {B : Code} {c₀ b : Int} {Γ : List Sh} {ρ : List VIRC.Val} {S : Sh} {v : VIRC.Val} (hρ : EnvOk B c₀ b Γ ρ) (hv : Has B c₀ b S v) :
    EnvOk B c₀ b (S :: Γ) (v :: ρ) := by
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

theorem has_self {B : Code} {c₀ b : Int} : Has B c₀ b .self (.code true B) := by
  show VIRC.Val.code true B = .code true B
  rfl

/-- Each of the values has its shape, and there are as many. -/
def HasL (B : Code) (c₀ b : Int) : List Sh → List VIRC.Val → Prop
  | [], [] => True
  | S :: Ss, v :: vs => Has B c₀ b S v ∧ HasL B c₀ b Ss vs
  | _, _ => False

theorem two_of {B : Code} {c₀ b : Int} {S T : Sh} : ∀ {ws : List VIRC.Val}, HasL B c₀ b [S, T] ws → ∃ v w, ws = [v, w] ∧ Has B c₀ b S v ∧ Has B c₀ b T w
  | [], h => h.elim
  | [_], h => h.2.elim
  | [v, w], h => ⟨v, w, rfl, h.1, h.2.1⟩
  | _ :: _ :: _ :: _, h => h.2.2.elim

theorem two_ints {x y : Int} {cs : List VIRL2.Const} (h : [VIRC.Val.const (.int x), VIRC.Val.const (.int y)].mapM Val.asConst = some cs) :
    cs = [.int x, .int y] := by
  have e : [VIRC.Val.const (.int x), VIRC.Val.const (.int y)].mapM Val.asConst = some [.int x, .int y] := rfl
  exact Option.some.inj (h.symm.trans e)

theorem shP_sound {B : Code} {c₀ b : Int} {p : L1.Prim} {Ss : List Sh} {ws : List VIRC.Val} {cs : List VIRL2.Const} {c : VIRL2.Const}
    (h : HasL B c₀ b Ss ws) (hcs : ws.mapM Val.asConst = some cs) (hc : pInterp p cs = some c) : Has B c₀ b (shP p Ss) (.const c) := by
  unfold shP
  split
  · rename_i x y
    obtain ⟨v, w, rfl, hv, hw⟩ := two_of h
    have hv' : v = .const (.int x) := hv
    have hw' : w = .const (.int y) := hw
    subst hv' hw'
    obtain rfl := two_ints hcs
    have e : c = .int (x + y) := (Option.some.inj ((show pInterp .add [.int x, .int y] = some (.int (x + y)) from rfl).symm.trans hc)).symm
    rw [e]
    rfl
  · rename_i x y
    obtain ⟨v, w, rfl, hv, hw⟩ := two_of h
    have hv' : v = .const (.int (b + x)) := hv
    have hw' : w = .const (.int y) := hw
    subst hv' hw'
    obtain rfl := two_ints hcs
    have e : c = .int (b + x + y) := (Option.some.inj ((show pInterp .add [.int (b + x), .int y] = some (.int (b + x + y)) from rfl).symm.trans hc)).symm
    show VIRC.Val.const c = .const (.int (b + (x + y)))
    rw [e, Int.add_assoc]
  · rename_i x y
    obtain ⟨v, w, rfl, hv, hw⟩ := two_of h
    have hv' : v = .const (.int x) := hv
    have hw' : w = .const (.int y) := hw
    subst hv' hw'
    obtain rfl := two_ints hcs
    have e : c = .int (x - y) := (Option.some.inj ((show pInterp .sub [.int x, .int y] = some (.int (x - y)) from rfl).symm.trans hc)).symm
    rw [e]
    rfl
  · rename_i x y
    obtain ⟨v, w, rfl, hv, hw⟩ := two_of h
    have hv' : v = .const (.int (b + x)) := hv
    have hw' : w = .const (.int y) := hw
    subst hv' hw'
    obtain rfl := two_ints hcs
    have e : c = .int (b + x - y) := (Option.some.inj ((show pInterp .sub [.int (b + x), .int y] = some (.int (b + x - y)) from rfl).symm.trans hc)).symm
    show VIRC.Val.const c = .const (.int (b + (x - y)))
    rw [e, Int.add_sub_assoc]
  · exact True.intro

mutual
theorem eval_sh {B : Code} {c₀ b : Int} {Γ : List Sh} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ b Γ ρ) :
    ∀ (o : Opd) {v : VIRC.Val}, Opd.eval ρ o = some v → Has B c₀ b (shO Γ o) v
  | .var n, v, h => by
    simp only [Opd.eval] at h
    simp only [shO]
    exact hρ n v h
  | .const c, v, h => by
    simp only [Opd.eval, Option.some.injEq] at h
    subst h
    simp only [shO]
    cases c with
    | int n => show VIRC.Val.const (.int n) = .const (.int n); rfl
    | _ => exact True.intro
  | .prim p os, v, h => by
    simp only [Opd.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, cs, hcs, c, hc, rfl⟩ := h
    simp only [shO]
    exact shP_sound (evalL_sh hρ os hws) hcs hc
  | .code _ _, _, _ => by simp only [shO]; exact True.intro
  | .inl _, _, _ => by simp only [shO]; exact True.intro
  | .inr _, _, _ => by simp only [shO]; exact True.intro
  | .pair x y, v, h => by
    simp only [Opd.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    simp only [shO]
    exact ⟨p, q, rfl, eval_sh hρ x hp, eval_sh hρ y hq⟩
  | .fst o, v, h => by
    simp only [Opd.eval, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hv := eval_sh hρ o hx
    simp only [shO]
    cases hS : shO Γ o with
    | pair s t =>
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
    | pair s t =>
      rw [hS] at hv
      obtain ⟨p, q, rfl, -, hq⟩ := hv
      have e : q = v := Option.some.inj h
      rw [← e]
      exact hq
    | _ => exact True.intro
theorem evalL_sh {B : Code} {c₀ b : Int} {Γ : List Sh} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ b Γ ρ) :
    ∀ (os : List Opd) {ws : List VIRC.Val}, Opd.evalL ρ os = some ws → HasL B c₀ b (shL Γ os) ws
  | [], ws, h => by
    simp only [Opd.evalL, Option.some.injEq] at h
    subst h
    simp only [shL]
    exact True.intro
  | o :: os, ws, h => by
    simp only [Opd.evalL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    simp only [shL]
    exact ⟨eval_sh hρ o hw, evalL_sh hρ os hws'⟩
end

theorem decd_sound {B : Code} {c₀ b : Int} {Γ : List Sh} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ b Γ ρ) {o : Opd} {r : Bool} (hd : decd Γ o = some r)
    {v : VIRC.Val} (h : Opd.eval ρ o = some v) : v = .const (.bool r) := by
  unfold decd at hd
  split at hd
  · rename_i os
    split at hd
    · rename_i x y he
      simp only [Opd.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ws, hws, cs, hcs, c, hc, rfl⟩ := h
      have hL := evalL_sh hρ os hws
      rw [he] at hL
      obtain ⟨p, q, rfl, hp, hq⟩ := two_of hL
      have hp' : p = .const (.int x) := hp
      have hq' : q = .const (.int y) := hq
      subst hp' hq'
      obtain rfl := two_ints hcs
      have e : c = .bool (decide (x = y)) := (Option.some.inj ((show pInterp .eq [.int x, .int y] = some (.bool (decide (x = y))) from rfl).symm.trans hc)).symm
      rw [e, Option.some.inj hd]
    · cases hd
  · cases hd

theorem cons_const {w : VIRC.Val} {ws : List VIRC.Val} {cs : List VIRL2.Const} (h : (w :: ws).mapM Val.asConst = some cs) :
    ∃ c cs', cs = c :: cs' ∧ w = .const c ∧ ws.mapM Val.asConst = some cs' := by
  rw [List.mapM_cons] at h
  cases w with
  | const c =>
    cases hr : ws.mapM Val.asConst with
    | none => simp [Val.asConst, hr] at h
    | some bs =>
      simp [Val.asConst, hr] at h
      exact ⟨c, bs, h.symm, rfl, rfl⟩
  | _ => simp [Val.asConst] at h

/-- An access that reads well for the buffer is at the buffer's cell b. -/
theorem atIdx_sound {B : Code} {c₀ b : Int} {Γ : List Sh} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ b Γ ρ) {os : List Opd} (ho : atIdx (shL Γ os) = true)
    {ws : List VIRC.Val} (hws : Opd.evalL ρ os = some ws) {cs : List VIRL2.Const} (hcs : ws.mapM Val.asConst = some cs) {p i : Int} {l : List Atom₂}
    (hl : cs.map (@Atom.const S₂) = .const (.cap p) :: .const (.int i) :: l) : p = c₀ ∧ i = b := by
  have hL := evalL_sh hρ os hws
  unfold atIdx at ho
  split at ho
  · rename_i k rest he
    have hk : k = 0 := of_decide_eq_true ho
    rw [he] at hL
    match ws, hL, hcs with
    | [], hL, _ => exact hL.elim
    | [_], hL, _ => exact hL.2.elim
    | v :: w :: ws', hL, hcs =>
      obtain ⟨c, cs₁, rfl, rfl, hcs₁⟩ := cons_const hcs
      obtain ⟨c', cs₂, rfl, rfl, -⟩ := cons_const hcs₁
      have h1 : VIRC.Val.const c = .const (.cap c₀) := hL.1
      have h2 : VIRC.Val.const c' = .const (.int (b + k)) := hL.2.1
      injection h1 with h1
      injection h2 with h2
      rw [List.map_cons, List.map_cons, h1, h2] at hl
      injection hl with e1 hl
      injection hl with e2 _
      injection e1 with e1
      injection e2 with e2
      injection e1 with e1
      injection e2 with e2
      exact ⟨e1.symm, by omega⟩
  · exact no_fit ho

/-- An access that reads well as another pointer's is not the buffer's. -/
theorem other_sound {B : Code} {c₀ b : Int} {Γ : List Sh} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ b Γ ρ) {os : List Opd} (ho : other (shL Γ os) = true)
    {ws : List VIRC.Val} (hws : Opd.evalL ρ os = some ws) {cs : List VIRL2.Const} (hcs : ws.mapM Val.asConst = some cs) {p : Int} {l : List Atom₂}
    (hl : cs.map (@Atom.const S₂) = .const (.cap p) :: l) : p ≠ c₀ := by
  have hL := evalL_sh hρ os hws
  unfold other at ho
  split at ho
  · rename_i rest he
    rw [he] at hL
    match ws, hL, hcs with
    | [], hL, _ => exact hL.elim
    | v :: ws', hL, hcs =>
      obtain ⟨c, cs₁, rfl, rfl, -⟩ := cons_const hcs
      have h1 : VIRC.Val.const c ≠ .const (.cap c₀) := hL.1
      rw [List.map_cons] at hl
      injection hl with e1 _
      injection e1 with e1
      intro e
      exact h1 (by rw [e1, e])
  · exact no_fit ho

/-- A call hands on a value of the shape that belongs to its tag, at b or at b + 1. -/
theorem callOk_sound {B : Code} {c₀ b : Int} {T : List Int} {L : Int → Sh} {z : Bool} (hz : z = true → b = 0) {S : Sh} (h : callOk T L z S = true)
    {v : VIRC.Val} (hv : Has B c₀ b S v) : ∃ t ∈ T, ∃ b', b ≤ b' ∧ Has B c₀ b' (L t) v := by
  unfold callOk at h
  split at h
  · rename_i t s
    rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨⟨u, hu, hut⟩, hf⟩ := h
    have e : u = t := of_decide_eq_true hut
    rw [e] at hu
    rcases hf with hf | hf
    · exact ⟨t, hu, b + 0, by omega, fits_sound hz _ _ hf hv⟩
    · exact ⟨t, hu, b + 1, by omega, fits_sound hz _ _ hf hv⟩
  · exact no_fit h

/-- A state of the program, at the number b: its code reads well, with no frame under it but that of a bare binding. -/
inductive Inv (B : Code) (c₀ : Int) (T : List Int) (L : Int → Sh) : Int → St → Prop where
  | done {b : Int} (v : VIRC.Val) : Inv B c₀ T L b (.done v)
  | run {b : Int} {z : Bool} {Γ : List Sh} {c : Code} {ρ : List VIRC.Val} (hz : z = true → b = 0) (hρ : EnvOk B c₀ b Γ ρ) (hc : ck T L z Γ c = true) :
      Inv B c₀ T L b (.run c ρ [])
  | bind {b : Int} {z : Bool} {Γ : List Sh} {o : Opd} {c : Code} {ρ : List VIRC.Val} (hz : z = true → b = 0) (hρ : EnvOk B c₀ b Γ ρ)
      (hc : ck T L z (shO Γ o :: Γ) c = true) : Inv B c₀ T L b (.run (.ret o) ρ [(c, ρ)])
  | start {Γ : List Sh} {x : Opd} {ρ : List VIRC.Val} (hρ : EnvOk B c₀ 0 Γ ρ) (hc : ck T L true [shO Γ x, .self] B = true) :
      Inv B c₀ T L 0 (.run (.app (.code true B) x) ρ [])

/-- **One step:** b does not fall, and the cells of the buffer below b stay. -/
theorem step_up {B : Code} {c₀ : Int} {T : List Int} {L : Int → Sh} (hB : ∀ t ∈ T, ck T L false [L t, .self] B = true) {I I' : St × Store}
    (h : stepIR I = some I') {b : Int} (hs : Inv B c₀ T L b I.1) :
    ∃ b', b ≤ b' ∧ Inv B c₀ T L b' I'.1 ∧ ∀ a : Int, a < c₀ + b → I'.2.H.lookup a = I.2.H.lookup a := by
  obtain ⟨s, σ⟩ := I
  have hs' : Inv B c₀ T L b s := hs
  cases hs' with
  | done v => simp [stepIR] at h
  | bind hz hρ hc =>
    simp only [stepIR, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨b, Int.le_refl _, .run hz (cons_sh hρ (eval_sh hρ _ hv)) hc, fun _ _ => rfl⟩
  | start hρ hc =>
    simp only [stepIR] at h
    split at h
    · rename_i b' v h₁ h₂
      exact absurd h₁ (by simp [Opd.eval])
    · rename_i b' v h₁ h₂
      have e : B = b' := by simpa [Opd.eval] using h₁
      simp only [Option.some.injEq] at h
      subst h
      rw [← e]
      exact ⟨0, Int.le_refl _, .run (fun _ => rfl) (cons_sh (cons_sh nil_sh has_self) (eval_sh hρ _ h₂)) hc, fun _ _ => rfl⟩
    · simp at h
  | @run _ z Γ c ρ hz hρ hc =>
    cases c with
    | ret o =>
      simp only [stepIR, Option.map_eq_some_iff] at h
      obtain ⟨v, -, rfl⟩ := h
      exact ⟨b, Int.le_refl _, .done v, fun _ _ => rfl⟩
    | letE c₁ c₂ =>
      simp only [stepIR, Option.some.injEq] at h
      subst h
      cases c₁ with
      | ret o => exact ⟨b, Int.le_refl _, .bind hz hρ hc, fun _ _ => rfl⟩
      | _ => exact no_fit hc
    | letOp op os c' =>
      simp only [ck, Bool.and_eq_true] at hc
      have ha : op ≠ .alloc := by
        rintro rfl
        exact no_fit hc.1
      have hf : op ≠ .free := by
        rintro rfl
        exact no_fit hc.1
      have hnew : ∀ w, Inv B c₀ T L b (.run c' (w :: ρ) []) := fun w => .run hz (cons_sh (S := .any) hρ True.intro) hc.2
      simp only [stepIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ws, hws, r, hr, rfl⟩ := h
      simp only [opIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨cs, hcs, r', hr', rfl⟩ := hr
      rcases op_inv ha hf hr' with ⟨p, i, v, -, -, -, rfl⟩ | ⟨p, i, v, σ', hop, hl, hst, rfl⟩ | ⟨q, c, -, -, rfl⟩
      · exact ⟨b, Int.le_refl _, hnew _, fun _ _ => rfl⟩
      · subst hop
        obtain ⟨e1, e2⟩ := atIdx_sound hρ hc.1 hws hcs hl
        obtain ⟨m, hR, h0, hi, rfl⟩ := store_inv hst
        exact ⟨b, Int.le_refl _, hnew _, fun a h1 => Finmap.lookup_insert_of_ne _ (by omega)⟩
      · exact ⟨b, Int.le_refl _, hnew _, fun _ _ => rfl⟩
    | app f x =>
      simp only [ck, Bool.and_eq_true] at hc
      simp only [stepIR] at h
      split at h
      · rename_i b' v h₁ h₂
        have hb : VIRC.Val.code false b' = .code true B := fits_sound (B := B) (c₀ := c₀) hz _ _ hc.1 (eval_sh hρ f h₁)
        cases hb
      · rename_i b' v h₁ h₂
        have hb : VIRC.Val.code true b' = .code true B := fits_sound (B := B) (c₀ := c₀) hz _ _ hc.1 (eval_sh hρ f h₁)
        have e : b' = B := (VIRC.Val.code.inj hb).2
        obtain ⟨t, ht, b₁, hle, hx⟩ := callOk_sound (B := B) (c₀ := c₀) hz hc.2 (eval_sh hρ x h₂)
        simp only [Option.some.injEq] at h
        subst h
        rw [e]
        exact ⟨b₁, hle, .run (z := false) (fun h => absurd h Bool.false_ne_true) (cons_sh (cons_sh nil_sh has_self) hx) (hB t ht), fun _ _ => rfl⟩
      · simp at h
    | ite o c₁ c₂ =>
      have key : ∀ r : Bool, Opd.eval ρ o = some (.const (.bool r)) → ck T L z Γ (if r = true then c₁ else c₂) = true := by
        intro r hr
        simp only [ck] at hc
        split at hc
        · rename_i he
          have e := decd_sound hρ he hr
          injection e with e
          injection e with e
          rw [e]
          exact hc
        · rename_i he
          have e := decd_sound hρ he hr
          injection e with e
          injection e with e
          rw [e]
          exact hc
        · rw [Bool.and_eq_true] at hc
          cases r with
          | true => exact hc.1
          | false => exact hc.2
      simp only [stepIR] at h
      split at h
      · rename_i he
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨b, Int.le_refl _, .run hz hρ (key true he), fun _ _ => rfl⟩
      · rename_i he
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨b, Int.le_refl _, .run hz hρ (key false he), fun _ _ => rfl⟩
      · simp at h
    | case o c₁ c₂ => exact no_fit hc

theorem run_up {B : Code} {c₀ : Int} {T : List Int} {L : Int → Sh} (hB : ∀ t ∈ T, ck T L false [L t, .self] B = true) {n : Nat} {I t : St × Store}
    (h : IRN n I t) : ∀ {b : Int}, Inv B c₀ T L b I.1 →
      ∃ b', b ≤ b' ∧ Inv B c₀ T L b' t.1 ∧ ∀ a : Int, a < c₀ + b → t.2.H.lookup a = I.2.H.lookup a := by
  induction h with
  | refl s => exact fun hs => ⟨_, Int.le_refl _, hs, fun _ _ => rfl⟩
  | step hst _ ih =>
    intro b hs
    obtain ⟨b₁, h1, h2, h3⟩ := step_up hB hst hs
    obtain ⟨b₂, g1, g2, g3⟩ := ih h2
    exact ⟨b₂, Int.le_trans h1 g1, g2, fun a ha => (g3 a (by omega)).trans (h3 a ha)⟩

/-! ## 4. Where the short buffer refuses -/

/-- **The access that the short buffer refuses is not below its end.** υ under τ, c₀ a region of m cells in υ, and every other region of τ as long in υ. A step that τ takes and υ refuses, in a state that reads well at b: m ≤ b. -/
theorem refused_at {B : Code} {c₀ : Int} {T : List Int} {L : Int → Sh} {υ τ : Store} (hs : Under υ τ) {m : Nat} (hq : υ.R.lookup c₀ = some m)
    (hsame : ∀ (p : Int) (n : Nat), p ≠ c₀ → τ.R.lookup p = some n → υ.R.lookup p = some n) {b : Int} {c : Code} {ρ : List VIRC.Val} {k : List VIRC.Frame}
    {I : St × Store} (hI : Inv B c₀ T L b (.run c ρ k)) (h : stepIR (.run c ρ k, τ) = some I) (hn : stepIR (.run c ρ k, υ) = none) : (m : Int) ≤ b := by
  by_cases hl : ∃ op os c', c = .letOp op os c'
  · obtain ⟨op, os, c', rfl⟩ := hl
    cases hI with
    | run hz hρ hc =>
      simp only [ck, Bool.and_eq_true] at hc
      have ha : op ≠ .alloc := by
        rintro rfl
        exact no_fit hc.1
      have hf : op ≠ .free := by
        rintro rfl
        exact no_fit hc.1
      simp only [stepIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ws, hws, r, hr, rfl⟩ := h
      simp only [opIR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨cs, hcs, r', hr', rfl⟩ := hr
      have hn' : opStep op (cs.map Atom.const) υ = none := by
        cases ho : opStep op (cs.map Atom.const) υ with
        | none => rfl
        | some y => simp only [stepIR, hws, Option.bind_some, opIR, hcs, ho, Option.map_some, reduceCtorEq] at hn
      by_contra hlt
      rcases op_inv ha hf hr' with ⟨p, i, v, hop, hl, hv, rfl⟩ | ⟨p, i, v, τ', hop, hl, hv, rfl⟩ | ⟨q, c, hop, hc', rfl⟩
      · subst hop
        rw [hl] at hn'
        obtain ⟨n', hR, h0, hi, -⟩ := load_inv hv
        obtain ⟨n, hRn, hag⟩ := hs p n' hR
        have hin : i < (n : Int) := by
          have h1 : (atIdx (shL _ os) || other (shL _ os)) = true := hc.1
          rw [Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · obtain ⟨e1, e2⟩ := atIdx_sound hρ h1 hws hcs hl
            rw [e1, hq] at hRn
            have e3 : m = n := Option.some.inj hRn
            omega
          · have e4 := hsame p n' (other_sound hρ h1 hws hcs hl) hR
            have e3 : n = n' := Option.some.inj (hRn.symm.trans e4)
            omega
        obtain ⟨w, hw, -⟩ := hag i h0 hin
        simp only [opStep, load_in hRn h0 hin hw, Option.map_some, reduceCtorEq] at hn'
      · subst hop
        rw [hl] at hn'
        obtain ⟨n', hR, h0, hi, -⟩ := store_inv hv
        obtain ⟨n, hRn, -⟩ := hs p n' hR
        obtain ⟨e1, e2⟩ := atIdx_sound hρ hc.1 hws hcs hl
        have hin : i < (n : Int) := by
          rw [e1, hq] at hRn
          have e3 : m = n := Option.some.inj hRn
          omega
        simp only [opStep, store_in v hRn h0 hin, Option.map_some, reduceCtorEq] at hn'
      · subst hop
        simp only [opStep, hc', Option.map_some, reduceCtorEq] at hn'
  · have hc' : ∀ op os c', c ≠ .letOp op os c' := fun op os c' e => hl ⟨op, os, c', e⟩
    have h₁ := step_ctl (ρ := ρ) (k := k) hc' τ υ
    rw [h, hn] at h₁
    cases h₁

/-! ## 5. A run, and a run of the source -/

/-- SmallRoom.lean's `run_under` with the large run's state at the refusal: the small run is refused in a state that the large run reaches too, and from which it goes on to its end. -/
theorem run_refused {n : Nat} {I t : St × Store} (h : IRN n I t) : ∀ {υ : Store}, Under υ I.2 →
    (∀ m c ρ k τ', IRN m I (.run c ρ k, τ') → S3.NoAF c) →
    (∃ m n' c ρ k υ' τ₁ I₂, IRN m (I.1, υ) (.run c ρ k, υ') ∧ stepIR (.run c ρ k, υ') = none ∧ (∀ o, c ≠ .ret o) ∧
      IRN m I (.run c ρ k, τ₁) ∧ stepIR (.run c ρ k, τ₁) = some I₂ ∧ IRN n' I₂ t ∧ Kept υ I.2 υ' τ₁) ∨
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
      · exact .inl ⟨0, n₀, c, ρ, k, υ, τ, I₁, .refl _, hn, hr, .refl _, hst, hrest, Kept.refl hs'⟩
      · have hN' : ∀ m c ρ k τ', IRN m I₁ (.run c ρ k, τ') → S3.NoAF c := fun m c' ρ' k' τ' hm => hN (m + 1) c' ρ' k' τ' (.step hst hm)
        rcases ih hk.1 hN' with ⟨m, n', c', ρ', k', υ', τ₁, I₂, hm, hn, hr, hmτ, hsτ, hre, hk'⟩ | ⟨υ', hm, hk'⟩
        · exact .inl ⟨m + 1, n', c', ρ', k', υ', τ₁, I₂, .step hu hm, hn, hr, .step hst hmτ, hsτ, hre, hk.trans hk'⟩
        · exact .inr ⟨υ', .step hu hm, hk.trans hk'⟩

theorem ckP_inv {T : List Int} {L : Int → Sh} {Γ : List Sh} {c : Code} (h : ckP T L Γ c = true) :
    ∃ B x, c = .app (.code true B) x ∧ ck T L true [shO Γ x, .self] B = true ∧ ∀ t ∈ T, ck T L false [L t, .self] B = true := by
  unfold ckP at h
  split at h
  · rename_i B x
    rw [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨B, x, rfl, h.1, h.2⟩
  · exact no_fit h

/-- **A buffer that is too short is full at the fault, with what the full run leaves there.** e is a term that the compiler's fragment takes, vs its arguments, and its code reads well for the buffer c₀. The run at the large store τ, where the buffer has its whole length, returns with τ', and a cell beyond the small regions has changed. υ is under τ, c₀ has m cells there, and every other region of τ is as long in υ. Then a run of e from υ faults, with υ's regions, with every cell beyond as it was, and each of the m cells holds what it holds in τ'. -/
theorem small_fills (e : Tm₂) (vs : List Atom₂) (n₀ : Nat) (hw : Tm.wfB n₀ e = true) (hf : Tm.fnOk e = true) (hlen : vs.length = n₀) (hg : Good vs)
    (haf : afT (lowerT e) = true) (hav : ∀ v ∈ vs.map valOf, afV v = true)
    {T : List Int} {L : Int → Sh} {Γ : List Sh} (hck : ckP T L Γ (lowerT e) = true) {c₀ : Int} (hΓ : ∀ B, EnvOk B c₀ 0 Γ (vs.map valOf))
    {υ τ τ' : Store} (hs : Under υ τ) {m n' : Nat} (hq : υ.R.lookup c₀ = some m) (hqτ : τ.R.lookup c₀ = some n')
    (hsame : ∀ (p : Int) (n : Nat), p ≠ c₀ → τ.R.lookup p = some n → υ.R.lookup p = some n)
    {a w : Atom₂} (hrun : Steps₂ (instL 0 vs e, τ) (.ret a, τ')) (hev : Atom.eval a = some w)
    {x : Int} (hx : Beyond υ τ x) (hne : τ'.H.lookup x ≠ τ.H.lookup x) :
    ∃ S, Steps₂ (instL 0 vs e, υ) S ∧ Faults S ∧ S.2.R = υ.R ∧ (∀ b, Beyond υ τ b → S.2.H.lookup b = υ.H.lookup b) ∧
      ∀ i : Nat, i < m → S.2.H.lookup (c₀ + (i : Int)) = τ'.H.lookup (c₀ + (i : Int)) := by
  obtain ⟨n, hn⟩ := SrcN.of_steps hrun
  obtain ⟨j, I, -, hI, hmI⟩ := sim_n hn (match_start e vs n₀ hw hf hlen hg τ)
  have hlast : stepIR I = some (.done (valOf w), τ') := match_ret hmI rfl hev
  have hdone := IRN.trans hI (.step hlast (.refl _))
  have h0 : afS (.run (lowerT e) (vs.map valOf) []) := ⟨haf, hav, fun f hf => by cases hf⟩
  rcases run_refused hdone hs (fun m c ρ k τ₁ h => noAF_of (run_af h h0)) with
    ⟨i, n₁, c, ρ, k, υ', τ₁, I₂, hi, hst, hnr, hiτ, hstτ, hrest, hu, hRυ, hRτ, hcell⟩ | ⟨υ', -, -, -, -, hc⟩
  · obtain ⟨S, hS, hF, e₂⟩ := faults_of_stuck (match_start e vs n₀ hw hf hlen hg υ) hi hst hnr
    obtain ⟨B, y, he, h1, hB⟩ := ckP_inv hck
    have hI0 : Inv B c₀ T L 0 (.run (lowerT e) (vs.map valOf) []) := by
      rw [he]
      exact .start (hΓ B) h1
    obtain ⟨b, -, hIb, -⟩ := run_up hB hiτ hI0
    have hmb : (m : Int) ≤ b := refused_at hu (by rw [hRυ]; exact hq) (fun p n hp hR => by rw [hRτ] at hR; rw [hRυ]; exact hsame p n hp hR) hIb hstτ hst
    obtain ⟨-, -, -, hkeep⟩ := run_up hB (.step hstτ hrest) hIb
    refine ⟨S, hS, hF, ?_, fun a ha => ?_, fun i hi => ?_⟩
    · rw [e₂]
      exact hRυ
    · rw [e₂]
      exact (hcell a ha).2
    · rw [e₂]
      obtain ⟨m', hm', hag⟩ := hu c₀ n' (by rw [hRτ]; exact hqτ)
      rw [hRυ, hq] at hm'
      have em : m = m' := Option.some.inj hm'
      obtain ⟨v, hv, hv'⟩ := hag i (by omega) (by omega)
      exact hv.trans (hv'.symm.trans (hkeep (c₀ + (i : Int)) (by omega)).symm)
  · exact absurd (hc x hx).1 hne

end Brownfield.RIS

#print axioms Brownfield.RIS.step_up
#print axioms Brownfield.RIS.refused_at
#print axioms Brownfield.RIS.small_fills
