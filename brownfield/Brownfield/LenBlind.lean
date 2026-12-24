/-
  row 1111 (PREDICTIONS-OVERFLOW, OV1 to OV3): THE CODE WITHOUT BOUNDS CHECKS DOES NOT LOOK AT A LENGTH. No program is named.
  Two calls of one program differ in length words only: in the one a pointer has the length of its buffer, in the other a longer one, enough for all that is written. If the word machine (`stepW`, which compares every index with the length) runs the second to its end, then the x86 code
  without checks runs the FIRST to its end, with the same memory at each step.
  - Part 1: shapes of words (a length, a known constant, any other word), and two lists of words that are equal but for lengths (`RelL`).
  - Part 2: `shO`, `shC`, `okT`: a Boolean reading of operands, code and table: a length reaches no arithmetic, index, stored value, address, condition, tag or label. Part 3: evaluation goes along (`evalW_rel`).
  - Part 4: one step (`step_tw`). Part 5: what a step of the x86 code asks, carried over (`stepU_ok`, `room_tw`). Part 6: the run (`blind_run`), and from the driver's call (`blind_x86`).
  What is asked of the longer call: every state of its run has what the compiler's proof asks (`StepOk`), none is out of room, a fault or an overflow.
  What it does NOT say: anything of a run that reads or writes where nothing is live, or that any program passes the reading.
-/
import Brownfield.UncheckedRun

namespace Brownfield.LB
open VIRC X86 S3
open Brownfield.UR

/-! ## 1. Shapes -/

inductive Sh where
  | len
  | con (n : Nat)
  | any
  deriving DecidableEq

def isVal : Sh → Bool
  | .len => false
  | _ => true

/-- Two words of one shape: of a length nothing is known. -/
def relW : Sh → W → W → Prop
  | .len, _, _ => True
  | .con n, x, y => x = y ∧ x.toNat = n
  | .any, x, y => x = y

theorem relW_any (x : W) : relW .any x x := (rfl : x = x)
theorem relW_con (x : W) : relW (.con x.toNat) x x := ⟨rfl, rfl⟩

theorem relW_val {s : Sh} {x y : W} (hs : isVal s = true) (h : relW s x y) : x = y := by
  cases s with
  | len => cases hs
  | con n => exact h.1
  | any => exact h

inductive RelL : List Sh → List W → List W → Prop
  | nil : RelL [] [] []
  | cons {s : Sh} {x y : W} {τ : List Sh} {ρ ρ' : List W} : relW s x y → RelL τ ρ ρ' → RelL (s :: τ) (x :: ρ) (y :: ρ')

section
variable {τ υ : List Sh} {ρ ρ' a b : List W}

theorem RelL.length (h : RelL τ ρ ρ') : ρ.length = τ.length ∧ ρ'.length = τ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem RelL.app (h : RelL τ ρ ρ') (g : RelL υ a b) : RelL (τ ++ υ) (ρ ++ a) (ρ' ++ b) := by
  induction h with
  | nil => exact g
  | cons h1 _ ih => exact .cons h1 ih

theorem RelL.take (h : RelL τ ρ ρ') : ∀ n, RelL (τ.take n) (ρ.take n) (ρ'.take n) := by
  induction h with
  | nil => intro n; cases n <;> exact .nil
  | cons h1 _ ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ n => exact .cons h1 (ih n)

theorem RelL.drop (h : RelL τ ρ ρ') : ∀ n, RelL (τ.drop n) (ρ.drop n) (ρ'.drop n) := by
  induction h with
  | nil => intro n; cases n <;> exact .nil
  | cons h1 h2 ih =>
    intro n
    cases n with
    | zero => exact .cons h1 h2
    | succ n => exact ih n

theorem RelL.get (h : RelL τ ρ ρ') : ∀ {i : Nat} {s : Sh}, τ[i]? = some s → ∃ x y, ρ[i]? = some x ∧ ρ'[i]? = some y ∧ relW s x y := by
  induction h with
  | nil => intro i s hs; simp at hs
  | @cons s x y τ ρ ρ' h1 _ ih =>
    intro i t ht
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      exact ⟨x, y, rfl, rfl, h1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at ht ⊢
      exact ih ht

theorem RelL.eq (h : RelL τ ρ ρ') (hv : τ.all isVal = true) : ρ = ρ' := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [relW_val hv.1 h1, ih hv.2]

end

/-- a says at least as much as b. -/
def leS : Sh → Sh → Bool
  | _, .len => true
  | .con a, .con b => a == b
  | .con _, .any => true
  | .any, .any => true
  | _, _ => false

def leL : List Sh → List Sh → Bool
  | [], [] => true
  | a :: s, b :: t => leS a b && leL s t
  | _, _ => false

theorem relW_le {a b : Sh} {x y : W} (h : leS a b = true) (g : relW a x y) : relW b x y := by
  cases b with
  | len => trivial
  | con m =>
    cases a with
    | con n =>
      have e : n = m := by simpa [leS] using h
      subst e
      exact g
    | len => simp [leS] at h
    | any => simp [leS] at h
  | any =>
    cases a with
    | con n => exact g.1
    | len => simp [leS] at h
    | any => exact g

theorem RelL.le {s t : List Sh} {ρ ρ' : List W} (h : RelL s ρ ρ') (g : leL s t = true) : RelL t ρ ρ' := by
  induction h generalizing t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons _ _ => simp [leL] at g
  | cons h1 _ ih =>
    cases t with
    | nil => simp [leL] at g
    | cons b t =>
      simp only [leL, Bool.and_eq_true] at g
      exact .cons (relW_le g.1 h1) (ih g.2)

theorem leS_refl (a : Sh) : leS a a = true := by cases a <;> simp [leS]

theorem leS_trans {a b c : Sh} (h : leS a b = true) (g : leS b c = true) : leS a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [leS]

theorem leL_refl : ∀ s : List Sh, leL s s = true
  | [] => rfl
  | a :: s => by simp only [leL, Bool.and_eq_true]; exact ⟨leS_refl a, leL_refl s⟩

theorem leL_trans : ∀ {a b c : List Sh}, leL a b = true → leL b c = true → leL a c = true
  | [], [], [], _, _ => rfl
  | x :: a, y :: b, z :: c, h, g => by
    simp only [leL, Bool.and_eq_true] at h g ⊢
    exact ⟨leS_trans h.1 g.1, leL_trans h.2 g.2⟩
  | [], _ :: _, _, h, _ => by simp [leL] at h
  | _ :: _, [], _, h, _ => by simp [leL] at h
  | [], [], _ :: _, _, g => by simp [leL] at g
  | _ :: _, _ :: _, [], _, g => by simp [leL] at g

def joinS : Sh → Sh → Sh
  | .con a, .con b => if a = b then .con a else .any
  | .len, _ => .len
  | _, .len => .len
  | _, _ => .any

def joinL : List Sh → List Sh → Option (List Sh)
  | [], [] => some []
  | a :: s, b :: t => (joinL s t).map (joinS a b :: ·)
  | _, _ => none

theorem le_joinS (a b : Sh) : leS a (joinS a b) = true ∧ leS b (joinS a b) = true := by
  cases a with
  | len => cases b <;> exact ⟨rfl, rfl⟩
  | any => cases b <;> exact ⟨rfl, rfl⟩
  | con n =>
    cases b with
    | len => exact ⟨rfl, rfl⟩
    | any => exact ⟨rfl, rfl⟩
    | con m =>
      by_cases e : n = m
      · subst e
        simp [joinS, leS]
      · simp [joinS, leS, e]

theorem le_joinL : ∀ {s t j : List Sh}, joinL s t = some j → leL s j = true ∧ leL t j = true
  | [], [], j, h => by
    simp only [joinL, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | a :: s, b :: t, j, h => by
    simp only [joinL, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨h1, h2⟩ := le_joinL hu
    simp only [leL, Bool.and_eq_true]
    exact ⟨⟨(le_joinS a b).1, h1⟩, (le_joinS a b).2, h2⟩
  | [], _ :: _, _, h => by simp [joinL] at h
  | _ :: _, [], _, h => by simp [joinL] at h

/-! ## 2. The reading -/

/-- The shapes of an operand's words; `none` where a length goes into an operator. -/
def shO (τ : List Sh) : WOpd → Option (List Sh)
  | .slice off n => if off + n ≤ τ.length then some ((τ.drop off).take n) else none
  | .imm ws => some (ws.map fun w => .con w.toNat)
  | .arith _ a b => (shO τ a).bind fun s => (shO τ b).bind fun t =>
    if s.length = 1 ∧ t.length = 1 ∧ s.all isVal = true ∧ t.all isVal = true then some [.any] else none
  | .bnot a => (shO τ a).bind fun s => if s.length = 1 ∧ s.all isVal = true then some [.any] else none
  | .cat a b => (shO τ a).bind fun s => (shO τ b).map fun t => s ++ t
  | .take n a => (shO τ a).map fun s => s.take n
  | .drop n a => (shO τ a).map fun s => s.drop n
  | .tag t pad a => (shO τ a).map fun s => .con t.toNat :: (s ++ List.replicate pad (.con 0))

/-- One word, and no length. -/
def valO (τ : List Sh) (o : WOpd) : Bool :=
  match shO τ o with
  | some [s] => isVal s
  | _ => false

def valsO (τ : List Sh) : List WOpd → Bool
  | [] => true
  | o :: os => (match shO τ o with | some s => s.all isVal | none => false) && valsO τ os

/-- By label: the shapes of what it is called with, and of what it gives. -/
abbrev Sig := List (List Sh × List Sh)

/-- The shapes of a code's result; `none` where a length goes where it may not. -/
def shC (S : Sig) : WCode → List Sh → Option (List Sh)
  | .ret o, τ => shO τ o
  | .letE c₁ c₂, τ => (shC S c₁ τ).bind fun r => shC S c₂ (r ++ τ)
  | .load off idx c, τ =>
    match τ[off]?, τ[off + 1]? with
    | some b, some _ => if (valO τ idx && isVal b) = true then shC S c (.any :: τ) else none
    | _, _ => none
  | .store off idx v c, τ =>
    match τ[off]?, τ[off + 1]? with
    | some b, some l => if (valO τ idx && valO τ v && isVal b) = true then shC S c (b :: l :: τ) else none
    | _, _ => none
  | .app f x, τ =>
    match shO τ f with
    | some [.con l] =>
      match S[l]? with
      | some (p, q) => (shO τ x).bind fun a => if leL a p = true then some q else none
      | none => none
    | _ => none
  | .ite o c₁ c₂, τ => if valO τ o = true then (shC S c₁ τ).bind fun a => (shC S c₂ τ).bind fun b => joinL a b else none
  | .case o n₁ n₂ c₁ c₂, τ =>
    match shO τ o with
    | some (t :: ws) => if isVal t = true then (shC S c₁ (ws.take n₁ ++ τ)).bind fun a => (shC S c₂ (ws.take n₂ ++ τ)).bind fun b => joinL a b else none
    | _ => none
  | .mop _ os c, τ => if valsO τ os = true then shC S c (.any :: τ) else none

/-- The body of the label l gives what S says, from what S says. -/
def okL (S : Sig) (tbl : Table) (l : Nat) : Bool :=
  match tbl[l]?, S[l]? with
  | some (fx, b), some (p, q) =>
    match shC S b (bif fx then p ++ [.con l] else p) with
    | some r => leL r q
    | none => false
  | _, _ => false

def okT (S : Sig) (tbl : Table) : Bool := (List.range S.length).all (okL S tbl)

theorem okT_at {S : Sig} {tbl : Table} (h : okT S tbl = true) {l : Nat} {p q : List Sh} (hS : S[l]? = some (p, q)) :
    ∃ fx b r, tbl[l]? = some (fx, b) ∧ shC S b (bif fx then p ++ [.con l] else p) = some r ∧ leL r q = true := by
  have hl : l < S.length := (List.getElem?_eq_some_iff.mp hS).1
  have h1 := List.all_eq_true.mp h l (List.mem_range.mpr hl)
  simp only [okL, hS] at h1
  split at h1
  · next fx b p' q' ht e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    split at h1
    · next r hr => exact ⟨fx, b, r, ht, hr, h1⟩
    · cases h1
  · cases h1

/-! ## 3. Evaluation -/

inductive RelR (s : List Sh) : WRes → WRes → Prop
  | ok {xs ys : List W} : RelL s xs ys → RelR s (.ok xs) (.ok ys)
  | ovf : RelR s .ovf .ovf

theorem rel_imm : ∀ ws : List W, RelL (ws.map fun w => .con w.toNat) ws ws
  | [] => .nil
  | w :: ws => .cons (relW_con w) (rel_imm ws)

theorem rel_rep : ∀ n : Nat, RelL (List.replicate n (.con 0)) (List.replicate n (0 : W)) (List.replicate n (0 : W))
  | 0 => .nil
  | n + 1 => .cons (relW_con (0 : W)) (rel_rep n)

theorem chk_rel (n : Int) : RelR [.any] (VIRC.chk n) (VIRC.chk n) := by
  unfold VIRC.chk
  split
  · exact .ok (.cons (relW_any _) .nil)
  · exact .ovf

theorem apply_rel (op : AOp) (x y : W) : RelR [.any] (op.apply x y) (op.apply x y) := by
  cases op with
  | add => exact chk_rel _
  | sub => exact chk_rel _
  | mul => exact chk_rel _
  | _ => exact .ok (.cons (relW_any _) .nil)

/-- One word that is no length: the same in both. -/
theorem RelL.single {s : List Sh} {xs ys : List W} (h : RelL s xs ys) (h1 : s.length = 1) (hv : s.all isVal = true) : ∃ x, xs = [x] ∧ ys = [x] := by
  have e := h.eq hv
  subst e
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (h.length.1.trans h1)
  exact ⟨x, hx, hx⟩

theorem evalW_rel {τ : List Sh} {ρ ρ' : List W} (h : RelL τ ρ ρ') : ∀ (o : WOpd) {s : List Sh}, shO τ o = some s → RelR s (evalW ρ o) (evalW ρ' o)
  | .slice off n, s, hs => by
    simp only [shO] at hs
    split at hs
    · next hn =>
      obtain rfl := Option.some.inj hs
      obtain ⟨l1, l2⟩ := h.length
      simp only [evalW]
      rw [if_pos (by omega), if_pos (by omega)]
      exact .ok ((h.drop off).take n)
    · cases hs
  | .imm ws, s, hs => by
    simp only [shO, Option.some.injEq] at hs
    subst hs
    simp only [evalW]
    exact .ok (rel_imm ws)
  | .arith op a b, s, hs => by
    simp only [shO, Option.bind_eq_some_iff] at hs
    obtain ⟨sa, ha, sb, hb, hs⟩ := hs
    split at hs
    · next hn =>
      obtain rfl := Option.some.inj hs
      obtain ⟨n1, n2, v1, v2⟩ := hn
      have ra := evalW_rel h a ha
      have rb := evalW_rel h b hb
      simp only [evalW]
      generalize evalW ρ a = xa at ra ⊢
      generalize evalW ρ' a = ya at ra ⊢
      generalize evalW ρ b = xb at rb ⊢
      generalize evalW ρ' b = yb at rb ⊢
      cases ra with
      | ovf => exact .ovf
      | ok ga =>
        obtain ⟨x, rfl, rfl⟩ := ga.single n1 v1
        cases rb with
        | ovf => exact .ovf
        | ok gb =>
          obtain ⟨y, rfl, rfl⟩ := gb.single n2 v2
          exact apply_rel op x y
    · cases hs
  | .bnot a, s, hs => by
    simp only [shO, Option.bind_eq_some_iff] at hs
    obtain ⟨sa, ha, hs⟩ := hs
    split at hs
    · next hn =>
      obtain rfl := Option.some.inj hs
      have ra := evalW_rel h a ha
      simp only [evalW]
      generalize evalW ρ a = xa at ra ⊢
      generalize evalW ρ' a = ya at ra ⊢
      cases ra with
      | ovf => exact .ovf
      | ok ga =>
        obtain ⟨x, rfl, rfl⟩ := ga.single hn.1 hn.2
        exact .ok (.cons (relW_any _) .nil)
    · cases hs
  | .cat a b, s, hs => by
    simp only [shO, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
    have ra := evalW_rel h a ha
    have rb := evalW_rel h b hb
    simp only [evalW]
    generalize evalW ρ a = xa at ra ⊢
    generalize evalW ρ' a = ya at ra ⊢
    generalize evalW ρ b = xb at rb ⊢
    generalize evalW ρ' b = yb at rb ⊢
    cases ra with
    | ovf => exact .ovf
    | ok ga =>
      cases rb with
      | ovf => exact .ovf
      | ok gb => exact .ok (ga.app gb)
  | .take n a, s, hs => by
    simp only [shO, Option.map_eq_some_iff] at hs
    obtain ⟨sa, ha, rfl⟩ := hs
    have ra := evalW_rel h a ha
    simp only [evalW]
    generalize evalW ρ a = xa at ra ⊢
    generalize evalW ρ' a = ya at ra ⊢
    cases ra with
    | ovf => exact .ovf
    | ok ga => exact .ok (ga.take n)
  | .drop n a, s, hs => by
    simp only [shO, Option.map_eq_some_iff] at hs
    obtain ⟨sa, ha, rfl⟩ := hs
    have ra := evalW_rel h a ha
    simp only [evalW]
    generalize evalW ρ a = xa at ra ⊢
    generalize evalW ρ' a = ya at ra ⊢
    cases ra with
    | ovf => exact .ovf
    | ok ga => exact .ok (ga.drop n)
  | .tag t pad a, s, hs => by
    simp only [shO, Option.map_eq_some_iff] at hs
    obtain ⟨sa, ha, rfl⟩ := hs
    have ra := evalW_rel h a ha
    simp only [evalW]
    generalize evalW ρ a = xa at ra ⊢
    generalize evalW ρ' a = ya at ra ⊢
    cases ra with
    | ovf => exact .ovf
    | ok ga => exact .ok (.cons (relW_con t) (ga.app (rel_rep pad)))

section
variable {τ : List Sh} {ρ ρ' : List W}

theorem evalW_val (h : RelL τ ρ ρ') {o : WOpd} {s : List Sh} (hs : shO τ o = some s) (hv : s.all isVal = true) : evalW ρ o = evalW ρ' o := by
  have r := evalW_rel h o hs
  generalize evalW ρ o = x at r ⊢
  generalize evalW ρ' o = y at r ⊢
  cases r with
  | ok g => rw [g.eq hv]
  | ovf => rfl

theorem valO_eq (h : RelL τ ρ ρ') {o : WOpd} (hv : valO τ o = true) : evalW ρ o = evalW ρ' o ∧ (evalW ρ o = .ovf ∨ ∃ x, evalW ρ o = .ok [x]) := by
  unfold valO at hv
  split at hv
  · next s hs =>
    have hv' : [s].all isVal = true := by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hv
    refine ⟨evalW_val h hs hv', ?_⟩
    have r := evalW_rel h o hs
    generalize evalW ρ o = x at r ⊢
    generalize evalW ρ' o = y at r
    cases r with
    | ok g =>
      obtain ⟨x, rfl, -⟩ := g.single rfl hv'
      exact .inr ⟨x, rfl⟩
    | ovf => exact .inl rfl
  · cases hv

theorem evalWL_eq (h : RelL τ ρ ρ') : ∀ os : List WOpd, valsO τ os = true → evalWL ρ os = evalWL ρ' os
  | [], _ => rfl
  | o :: os, hv => by
    simp only [valsO, Bool.and_eq_true] at hv
    obtain ⟨h1, h2⟩ := hv
    split at h1
    · next s hs =>
      simp only [evalWL]
      rw [evalW_val h hs h1, evalWL_eq h os h2]
    · cases h1

end

/-! ## 4. The step -/

/-- The frames that wait: the same code, environments that are equal but for lengths; R is the shape of the last result. -/
inductive OkK (S : Sig) (R : List Sh) : List Sh → List (WCode × List W) → List (WCode × List W) → Prop
  | nil {r : List Sh} : leL r R = true → OkK S R r [] []
  | cons {r τ r₁ r₂ : List Sh} {c : WCode} {ρ ρ' : List W} {k k' : List (WCode × List W)} :
    RelL τ ρ ρ' → shC S c (r ++ τ) = some r₁ → leL r₁ r₂ = true → OkK S R r₂ k k' → OkK S R r ((c, ρ) :: k) ((c, ρ') :: k')

theorem OkK.size {S : Sig} {R r : List Sh} {k k' : List (WCode × List W)} (h : OkK S R r k k') : kSize k = kSize k' ∧ k.length = k'.length := by
  induction h with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons g _ _ _ ih =>
    obtain ⟨g1, g2⟩ := g.length
    simp only [kSize, List.length_cons]
    omega

/-- Two states of the word machine that are equal but for lengths, with one memory. -/
inductive Tw (S : Sig) (R : List Sh) : WSt × WMem → WSt × WMem → Prop
  | run {c : WCode} {ρ ρ' : List W} {k k' : List (WCode × List W)} {m : WMem} {τ r₁ r : List Sh} :
    RelL τ ρ ρ' → shC S c τ = some r₁ → leL r₁ r = true → OkK S R r k k' → Tw S R (.run c ρ k, m) (.run c ρ' k', m)
  | done {ws ws' : List W} {m : WMem} : RelL R ws ws' → Tw S R (.done ws, m) (.done ws', m)

/-- **One step.** Where the word machine goes on from the state with the longer lengths, the machine without the bound goes on from the other, and the two stay equal but for lengths. -/
theorem step_tw {S : Sig} {R : List Sh} {tbl : Table} (hT : okT S tbl = true) {X X' Y' : WSt × WMem} (h : Tw S R X X') (hs : stepW tbl X' = some Y')
    (hf : Y'.1 ≠ .fault) (hv : Y'.1 ≠ .ovf) : ∃ Y, stepU tbl X = some Y ∧ Tw S R Y Y' := by
  cases h with
  | done _ => simp [stepW] at hs
  | @run c ρ ρ' k k' m τ r₁ r hρ hc hr hk =>
    cases c with
    | ret o =>
      simp only [shC] at hc
      have e := evalW_rel hρ o hc
      simp only [stepW] at hs
      simp only [stepU, stepW]
      generalize evalW ρ o = a at e ⊢
      generalize evalW ρ' o = b at e hs
      cases e with
      | ok g =>
        cases hk with
        | nil hR =>
          obtain rfl := Option.some.inj hs
          exact ⟨_, rfl, .done ((g.le hr).le hR)⟩
        | cons g2 hc2 hr2 hk2 =>
          obtain rfl := Option.some.inj hs
          exact ⟨_, rfl, .run ((g.le hr).app g2) hc2 hr2 hk2⟩
      | ovf =>
        obtain rfl := Option.some.inj hs
        exact absurd rfl hv
    | letE c₁ c₂ =>
      simp only [shC, Option.bind_eq_some_iff] at hc
      obtain ⟨r2, h1, h2⟩ := hc
      obtain rfl := Option.some.inj hs
      exact ⟨_, rfl, .run hρ h1 (leL_refl _) (.cons hρ h2 hr hk)⟩
    | load off idx c =>
      simp only [shC] at hc
      split at hc
      · next b l hb hl =>
        split at hc
        · next hq =>
          rw [Bool.and_eq_true] at hq
          obtain ⟨x, x', e1, e2, ex⟩ := hρ.get hb
          obtain ⟨y, y', e3, e4, -⟩ := hρ.get hl
          obtain rfl := relW_val hq.2 ex
          obtain ⟨ei, ho⟩ := valO_eq hρ hq.1
          simp only [stepW, e2, e4, ← ei] at hs
          simp only [stepU, e1, e3]
          rcases ho with ho | ⟨i, ho⟩
          · rw [ho] at hs
            obtain rfl := Option.some.inj hs
            exact absurd rfl hv
          · rw [ho] at hs ⊢
            simp only at hs ⊢
            split at hs
            · obtain rfl := Option.some.inj hs
              exact ⟨_, rfl, .run (.cons (relW_any _) hρ) hc hr hk⟩
            · obtain rfl := Option.some.inj hs
              exact absurd rfl hf
        · cases hc
      · cases hc
    | store off idx v c =>
      simp only [shC] at hc
      split at hc
      · next b l hb hl =>
        split at hc
        · next hq =>
          rw [Bool.and_eq_true, Bool.and_eq_true] at hq
          obtain ⟨x, x', e1, e2, ex⟩ := hρ.get hb
          obtain ⟨y, y', e3, e4, ey⟩ := hρ.get hl
          obtain rfl := relW_val hq.2 ex
          obtain ⟨ei, ho⟩ := valO_eq hρ hq.1.1
          obtain ⟨ew, hw⟩ := valO_eq hρ hq.1.2
          simp only [stepW, e2, e4, ← ei, ← ew] at hs
          simp only [stepU, e1, e3]
          rcases ho with ho | ⟨i, ho⟩
          · rw [ho] at hs
            obtain rfl := Option.some.inj hs
            exact absurd rfl hv
          · rcases hw with hw | ⟨z, hw⟩
            · rw [ho, hw] at hs
              obtain rfl := Option.some.inj hs
              exact absurd rfl hv
            · rw [ho, hw] at hs ⊢
              simp only at hs ⊢
              split at hs
              · obtain rfl := Option.some.inj hs
                exact ⟨_, rfl, .run (.cons ex (.cons ey hρ)) hc hr hk⟩
              · obtain rfl := Option.some.inj hs
                exact absurd rfl hf
        · cases hc
      · cases hc
    | app f x =>
      simp only [shC] at hc
      split at hc
      · next l hl =>
        split at hc
        · next p q hS =>
          simp only [Option.bind_eq_some_iff] at hc
          obtain ⟨a, ha, hc⟩ := hc
          split at hc
          · next hle =>
            obtain rfl := Option.some.inj hc
            have ef := evalW_rel hρ f hl
            have ex := evalW_rel hρ x ha
            simp only [stepW] at hs
            simp only [stepU, stepW]
            generalize evalW ρ f = f1 at ef ⊢
            generalize evalW ρ' f = f2 at ef hs
            generalize evalW ρ x = x1 at ex ⊢
            generalize evalW ρ' x = x2 at ex hs
            cases ef with
            | ovf =>
              obtain rfl := Option.some.inj hs
              exact absurd rfl hv
            | ok gf =>
              cases gf with
              | cons gw gn =>
                cases gn
                obtain ⟨rfl, rfl⟩ := gw
                cases ex with
                | ovf =>
                  obtain rfl := Option.some.inj hs
                  exact absurd rfl hv
                | ok gx =>
                  obtain ⟨fx, b, r2, ht, hb1, hb2⟩ := okT_at hT hS
                  simp only [ht] at hs ⊢
                  cases fx with
                  | false =>
                    obtain rfl := Option.some.inj hs
                    exact ⟨_, rfl, .run (gx.le hle) hb1 (leL_trans hb2 hr) hk⟩
                  | true =>
                    obtain rfl := Option.some.inj hs
                    exact ⟨_, rfl, .run ((gx.le hle).app (.cons (relW_con _) .nil)) hb1 (leL_trans hb2 hr) hk⟩
          · cases hc
        · cases hc
      · cases hc
    | ite o c₁ c₂ =>
      simp only [shC] at hc
      split at hc
      · next hq =>
        simp only [Option.bind_eq_some_iff] at hc
        obtain ⟨a, ha, b, hb, hj⟩ := hc
        obtain ⟨l1, l2⟩ := le_joinL hj
        obtain ⟨ei, ho⟩ := valO_eq hρ hq
        simp only [stepW, ← ei] at hs
        simp only [stepU, stepW]
        rcases ho with ho | ⟨i, ho⟩
        · rw [ho] at hs
          obtain rfl := Option.some.inj hs
          exact absurd rfl hv
        · rw [ho] at hs ⊢
          simp only at hs ⊢
          by_cases h1 : i = 1
          · rw [if_pos h1] at hs ⊢
            obtain rfl := Option.some.inj hs
            exact ⟨_, rfl, .run hρ ha (leL_trans l1 hr) hk⟩
          · rw [if_neg h1] at hs ⊢
            by_cases h2 : i = 0
            · rw [if_pos h2] at hs ⊢
              obtain rfl := Option.some.inj hs
              exact ⟨_, rfl, .run hρ hb (leL_trans l2 hr) hk⟩
            · rw [if_neg h2] at hs
              cases hs
      · cases hc
    | case o n₁ n₂ c₁ c₂ =>
      simp only [shC] at hc
      split at hc
      · next t ws ho =>
        split at hc
        · next hq =>
          simp only [Option.bind_eq_some_iff] at hc
          obtain ⟨a, ha, b, hb, hj⟩ := hc
          obtain ⟨l1, l2⟩ := le_joinL hj
          have e := evalW_rel hρ o ho
          simp only [stepW] at hs
          simp only [stepU, stepW]
          generalize evalW ρ o = x1 at e ⊢
          generalize evalW ρ' o = x2 at e hs
          cases e with
          | ovf =>
            obtain rfl := Option.some.inj hs
            exact absurd rfl hv
          | ok g =>
            cases g with
            | @cons _ i i' _ xs ys g1 g2 =>
              obtain rfl := relW_val hq g1
              simp only at hs ⊢
              by_cases h1 : i = 0
              · rw [if_pos h1] at hs ⊢
                obtain rfl := Option.some.inj hs
                exact ⟨_, rfl, .run ((g2.take n₁).app hρ) ha (leL_trans l1 hr) hk⟩
              · rw [if_neg h1] at hs ⊢
                by_cases h2 : i = 1
                · rw [if_pos h2] at hs ⊢
                  obtain rfl := Option.some.inj hs
                  exact ⟨_, rfl, .run ((g2.take n₂).app hρ) hb (leL_trans l2 hr) hk⟩
                · rw [if_neg h2] at hs
                  cases hs
        · cases hc
      · cases hc
    | mop q os c =>
      simp only [shC] at hc
      split at hc
      · next hq =>
        have e := evalWL_eq hρ os hq
        simp only [stepW, ← e] at hs
        simp only [stepU, stepW]
        generalize evalWL ρ os = a at hs ⊢
        cases a with
        | bad => cases hs
        | ovf =>
          obtain rfl := Option.some.inj hs
          exact absurd rfl hv
        | ok xs =>
          simp only at hs ⊢
          cases hd : decWL q.args xs with
          | none => rw [hd] at hs; cases hs
          | some cs =>
            rw [hd] at hs
            simp only at hs ⊢
            cases ha : q.apply cs with
            | none =>
              rw [ha] at hs
              obtain rfl := Option.some.inj hs
              exact absurd rfl hf
            | some z =>
              rw [ha] at hs
              obtain rfl := Option.some.inj hs
              exact ⟨_, rfl, .run (.cons (relW_any _) hρ) hc hr hk⟩
      · cases hc

/-! ## 5. What the x86 code asks of a step -/

/-- `StepOk` for a step without the bound: a load and a store ask for their own address to be live, whatever the length says. -/
def OkU (L : Lay3) : WSt → Prop
  | .run (.load off idx _) ρ _ => need idx ≤ L.bufN ∧ ∃ base len i, ρ[off]? = some base ∧ ρ[off + 1]? = some len ∧ evalW ρ idx = .ok [i] ∧ L.live (cellAddr base i)
  | .run (.store off idx v _) ρ _ => need idx ≤ L.bufN ∧ 1 + need v ≤ L.bufN ∧
    ∃ base len i x, ρ[off]? = some base ∧ ρ[off + 1]? = some len ∧ evalW ρ idx = .ok [i] ∧ evalW ρ v = .ok [x] ∧ L.live (cellAddr base i)
  | w => StepOk L w

/-- The state with the longer lengths has what the compiler's proof asks, and its step is no fault: then the other has what a step without the bound asks. -/
theorem stepU_ok {S : Sig} {R : List Sh} {tbl : Table} {L : Lay3} {X X' Y' : WSt × WMem} (h : Tw S R X X') (hs : stepW tbl X' = some Y')
    (hf : Y'.1 ≠ .fault) (hv : Y'.1 ≠ .ovf) (hok : StepOk L X'.1) : OkU L X.1 := by
  cases h with
  | done _ => trivial
  | @run c ρ ρ' k k' m τ r₁ r hρ hc hr hk =>
    cases c with
    | ret o => exact hok
    | letE c₁ c₂ => trivial
    | ite o c₁ c₂ => exact hok
    | case o n₁ n₂ c₁ c₂ => exact hok
    | load off idx c =>
      simp only [shC] at hc
      split at hc
      · next b l hb hl =>
        split at hc
        · next hq =>
          rw [Bool.and_eq_true] at hq
          obtain ⟨x, x', e1, e2, ex⟩ := hρ.get hb
          obtain ⟨y, y', e3, e4, -⟩ := hρ.get hl
          obtain rfl := relW_val hq.2 ex
          obtain ⟨ei, ho⟩ := valO_eq hρ hq.1
          obtain ⟨n1, cl⟩ := hok
          simp only [stepW, e2, e4, ← ei] at hs
          rcases ho with ho | ⟨i, ho⟩
          · rw [ho] at hs
            obtain rfl := Option.some.inj hs
            exact absurd rfl hv
          · rw [ho] at hs
            simp only at hs
            split at hs
            · next hb2 => exact ⟨n1, x, y, i, e1, e3, ho, cl x y' i e2 e4 hb2.1 hb2.2⟩
            · obtain rfl := Option.some.inj hs
              exact absurd rfl hf
        · cases hc
      · cases hc
    | store off idx v c =>
      simp only [shC] at hc
      split at hc
      · next b l hb hl =>
        split at hc
        · next hq =>
          rw [Bool.and_eq_true, Bool.and_eq_true] at hq
          obtain ⟨x, x', e1, e2, ex⟩ := hρ.get hb
          obtain ⟨y, y', e3, e4, -⟩ := hρ.get hl
          obtain rfl := relW_val hq.2 ex
          obtain ⟨ei, ho⟩ := valO_eq hρ hq.1.1
          obtain ⟨ew, hw⟩ := valO_eq hρ hq.1.2
          obtain ⟨n1, n2, cl, -⟩ := hok
          simp only [stepW, e2, e4, ← ei, ← ew] at hs
          rcases ho with ho | ⟨i, ho⟩
          · rw [ho] at hs
            obtain rfl := Option.some.inj hs
            exact absurd rfl hv
          · rcases hw with hw | ⟨z, hw⟩
            · rw [ho, hw] at hs
              obtain rfl := Option.some.inj hs
              exact absurd rfl hv
            · rw [ho, hw] at hs
              simp only at hs
              split at hs
              · next hb2 => exact ⟨n1, n2, x, y, i, z, e1, e3, ho, hw, cl x y' i e2 e4 hb2.1 hb2.2⟩
              · obtain rfl := Option.some.inj hs
                exact absurd rfl hf
        · cases hc
      · cases hc
    | app f x =>
      refine ⟨hok.1, fun h1 => ?_⟩
      simp only [shC] at hc
      split at hc
      · next l hl =>
        have e := evalW_rel hρ f hl
        rw [h1] at e
        cases e
      · cases hc
    | mop q os c =>
      simp only [shC] at hc
      split at hc
      · next hq =>
        refine ⟨hok.1, fun xs cs h1 h2 => hok.2 xs cs ?_ h2⟩
        rw [← evalWL_eq hρ os hq]
        exact h1
      · cases hc

theorem room_tw {S : Sig} {R : List Sh} {L : Lay3} {X X' : WSt × WMem} (h : Tw S R X X') (hr : ¬ ResWhy L X'.1) : ¬ ResWhy L X.1 := by
  cases h with
  | done _ => exact hr
  | run hρ _ _ hk =>
    obtain ⟨g1, g2⟩ := hρ.length
    obtain ⟨g3, g4⟩ := hk.size
    simp only [ResWhy, EnvOver, StkOver, List.length_cons] at hr ⊢
    omega

/-- One step of the machine without the bound, at x86. -/
theorem stepU_x86 {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {tbl : Table} (hTb : TblOk C p tbl) (hck : C.chk = false) {X Y : WSt × WMem} {s : Cpu}
    (h3 : R3 C p L X s) (hu : OkU L X.1) (hr : ¬ ResWhy L X.1) (hs : stepU tbl X = some Y) : ∃ n, R3 C p L Y (runP p n s) := by
  obtain ⟨w, m⟩ := X
  cases w with
  | done ws => simp [stepU, stepW] at hs
  | fault => simp [stepU, stepW] at hs
  | ovf => simp [stepU, stepW] at hs
  | run c ρ k =>
    by_cases hc : ∃ off idx v c', c = .store off idx v c'
    · obtain ⟨off, idx, v, c', rfl⟩ := hc
      obtain ⟨b1, b2, base, len, i, x, hb, hl, hi, hv, hlive⟩ := hu
      simp only [stepU, hb, hl, hi, hv, Option.some.injEq] at hs
      subst hs
      obtain ⟨n, -, h | ⟨-, -, h⟩⟩ := sim_storeU E h3 b1 b2 hck hb hl hi hv hlive
      · exact ⟨n, h⟩
      · exact absurd (Or.inl h) hr
    by_cases hd : ∃ off idx c', c = .load off idx c'
    · obtain ⟨off, idx, c', rfl⟩ := hd
      obtain ⟨b1, base, len, i, hb, hl, hi, hlive⟩ := hu
      simp only [stepU, hb, hl, hi, Option.some.injEq] at hs
      subst hs
      obtain ⟨n, -, h | ⟨-, -, h⟩⟩ := sim_loadU E h3 b1 hck hb hl hi hlive
      · exact ⟨n, h⟩
      · exact absurd (Or.inl h) hr
    · have hc' : ∀ off idx v c', c ≠ .store off idx v c' := fun off idx v c' e => hc ⟨off, idx, v, c', e⟩
      have hd' : ∀ off idx c', c ≠ .load off idx c' := fun off idx c' e => hd ⟨off, idx, c', e⟩
      have hw : stepW tbl (.run c ρ k, m) = some Y ∧ Y.1 ≠ .fault := by
        have e : stepU tbl (.run c ρ k, m) = (match stepW tbl (.run c ρ k, m) with | some (.fault, _) => none | r => r) := by
          cases c with
          | store off idx v c' => exact absurd rfl (hc' off idx v c')
          | load off idx c' => exact absurd rfl (hd' off idx c')
          | _ => rfl
        rw [e] at hs
        split at hs
        · cases hs
        · next hn => exact ⟨hs, fun hf => hn Y.2 (by rw [hs, ← hf])⟩
      have hok : StepOk L (.run c ρ k) := by
        cases c with
        | store off idx v c' => exact absurd rfl (hc' off idx v c')
        | load off idx c' => exact absurd rfl (hd' off idx c')
        | _ => exact hu
      obtain ⟨n, -, h | ⟨-, -, h⟩⟩ := sim_step E hTb h3 hok hw.1 fun _ => hw.2
      · exact ⟨n, h⟩
      · exact absurd h hr

/-! ## 6. The run -/

/-- **`blind_run`.** The word machine runs the call with the longer lengths to Z'. Then the x86 code without checks, from a machine that holds the call with the OTHER lengths, comes to a state that is Z' but for lengths, with the same memory. -/
theorem blind_run {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {tbl : Table} (hTb : TblOk C p tbl) (hck : C.chk = false) {S : Sig} {R : List Sh} (hT : okT S tbl = true)
    {n : Nat} {X' Z' : WSt × WMem} (hrun : WN tbl n X' Z') : ∀ {X : WSt × WMem} {s : Cpu}, Tw S R X X' → R3 C p L X s →
      (∀ j W₁, WN tbl j X' W₁ → StepOk L W₁.1) → (∀ j W₁, WN tbl j X' W₁ → ¬ ResWhy L W₁.1) → (∀ j W₁, WN tbl j X' W₁ → W₁.1 ≠ .fault ∧ W₁.1 ≠ .ovf) →
      ∃ Z N, Tw S R Z Z' ∧ R3 C p L Z (runP p N s) := by
  induction hrun with
  | refl W => intro X s h h3 _ _ _; exact ⟨X, 0, h, h3⟩
  | step hst _ ih =>
    intro X s h h3 hok hroom hend
    obtain ⟨hf, hv⟩ := hend 1 _ (.step hst (.refl _))
    obtain ⟨Y, hY, hTw⟩ := step_tw hT h hst hf hv
    obtain ⟨n₁, h1⟩ := stepU_x86 E hTb hck h3 (stepU_ok h hst hf hv (hok 0 _ (.refl _))) (room_tw h (hroom 0 _ (.refl _))) hY
    obtain ⟨Z, N, g1, g2⟩ := ih hTw h1 (fun j W₁ hj => hok (j + 1) W₁ (.step hst hj)) (fun j W₁ hj => hroom (j + 1) W₁ (.step hst hj)) (fun j W₁ hj => hend (j + 1) W₁ (.step hst hj))
    exact ⟨Z, n₁ + N, g1, by rw [runP_add]; exact g2⟩

/-- **`blind_x86`: FROM THE DRIVER'S CALL.** s is a machine that calls the program without checks with the words ρ₀. ρ₁ is ρ₀ but for lengths, and the word machine runs the call with ρ₁ to its end, with the words ws' and the memory m', in room and without a fault or an overflow.
Then from s, with the lengths of ρ₀, the program comes to its caller with ws' (but for lengths) and with the memory m'. -/
theorem blind_x86 {ilen : Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {p : Program} {L : Lay3} (hCdef : C = ctxOfB false ilen tbl main base) (hp : p = lower3B false ilen tbl main base)
    (hC : ∀ o, 1 ≤ ilen o) (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hT64 : tbl.length < 2 ^ 64) (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C))) {ρ₀ ρ₁ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hrip : s.rip = base)
    {S : Sig} {τ r R : List Sh} (hT : okT S tbl = true) (hρ : RelL τ ρ₀ ρ₁) (hm : shC S main τ = some r) (hr : leL r R = true)
    {n : Nat} {ws' : List W} {m' : WMem} (hrun : WN tbl n (.run main ρ₁ [], wm) (.done ws', m'))
    (hok : ∀ j W₁, WN tbl j (.run main ρ₁ [], wm) W₁ → StepOk L W₁.1) (hroom : ∀ j W₁, WN tbl j (.run main ρ₁ [], wm) W₁ → ¬ ResWhy L W₁.1)
    (hend : ∀ j W₁, WN tbl j (.run main ρ₁ [], wm) W₁ → W₁.1 ≠ .fault ∧ W₁.1 ≠ .ovf) :
    ∃ ws N, RelL R ws ws' ∧ R3 C p L (.done ws, m') (runP p N s) := by
  obtain ⟨hst, hF, hO, hRe, hM, hTbl⟩ := lower3_placed hCdef hp hC hb
  have E : StepEnv C p L := ⟨hL, hcanon, hretc, hF, hO, hRe⟩
  have hTb : TblOk C p tbl := ⟨by subst hCdef; rfl, by subst hCdef; exact hT64, hTbl⟩
  have hE : Entry C p L main ρ₀ wm s := ⟨hD.stopped, by rw [hrip]; exact hst, by rw [hrip]; exact hstub, hM, hD.r14, hD.rbx,
    hD.r12, hD.rsp, hD.ret, hD.cb16, hD.cb24, hD.rep, hD.words, hD.hi, hD.stk⟩
  obtain ⟨Z, N, h1, h2⟩ := blind_run E hTb (by subst hCdef; rfl) hT hrun (.run hρ hm hr (.nil (leL_refl R))) (entry_r3 E hE) hok hroom hend
  cases h1 with
  | done g => exact ⟨_, 3 + N, g, by rw [runP_add]; exact h2⟩

end Brownfield.LB

#print axioms Brownfield.LB.evalW_rel
#print axioms Brownfield.LB.step_tw
#print axioms Brownfield.LB.blind_run
#print axioms Brownfield.LB.blind_x86
