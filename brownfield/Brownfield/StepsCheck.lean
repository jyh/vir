/-
  STATUS-vir row 992 (PREDICTIONS-STEPS-CRC32), step 3: a checker for the number of machine steps of a compiled dispatcher. GENERIC: names no program.
  T's programs are loops written as tail calls of one function, the dispatcher: its argument holds a LABEL (which C block comes next) and the C
  function's variables. Here one word of the argument is tracked, x: for crc32_z, the length that is left. Its place is part of a label's claim,
  because it can change: crc32_z starts with the length in the C parameter's word and then counts in a copy. The checker reads the
  dispatcher's code once for each label, with
  - an ABSTRACT VALUE for every word: nothing known; a constant; x + c; the truth value of "a ≤ x ≤ b", or of its negation;
  - an interval for x, which a test on x makes smaller;
  - the price so far.
  It is given a table `T`: for label k two numbers and an interval, with the claim that from label k, with x in the interval, every run costs at most
  `a + b * x`. It accepts when each path from label k ends in a return within the claim, or in a call of a label k' whose own claim, at the x of that
  call, still fits. Both sides are linear in x, so the two ends of the interval decide (`line_le`).
  `cheap_label`: if it accepts every label, the claims hold. `cheap_main`: then a bound for the whole program, from its start.
  It refuses: `case`, a `letE` whose first part is more than a return, a call of anything but the dispatcher, a label that is not a constant. A
  refusal says nothing about the program.
-/
import Brownfield.StepsRun
import Brownfield.RoomTail

namespace Brownfield.NS
open VIRC S3 K7

/-! ## What is known of a word -/

/-- `top`: nothing. `con c`: it is c. `lin c`: it is x + c. `rng n a b`: it is the truth value of "a ≤ x ≤ b", negated if n. -/
inductive AV
  | top
  | con (c : W)
  | lin (c : W)
  | rng (n : Bool) (a b : Nat)

def AV.Holds (x : W) : AV → W → Prop
  | .top, _ => True
  | .con c, w => w = c
  | .lin c, w => w = x + c
  | .rng n a b, w => w = boolW (n ^^ decide (a ≤ x.toNat ∧ x.toNat ≤ b))

/-- Nothing is known of the words past the end of the list. -/
def av (l : List AV) (i : Nat) : AV := l.getD i .top

def notA : AV → AV
  | .con c => .con (1 - c)
  | .rng n a b => .rng (!n) a b
  | _ => .top

def arithA : AOp → AV → AV → AV
  | .eq, .con a, .con b => .con (boolW (decide (a = b)))
  | _, _, _ => .top

/-- The abstract value of an operand, word by word. It is right when the operand has a value (`evalA_sound`); an operand that overflows ends the run. -/
def evalA (ρ : List AV) : WOpd → List AV
  | .slice off len => (ρ.drop off).take len
  | .imm ws => ws.map .con
  | .arith op a b => [arithA op (av (evalA ρ a) 0) (av (evalA ρ b) 0)]
  | .bnot a => [notA (av (evalA ρ a) 0)]
  | .cat a b => evalA ρ a ++ evalA ρ b
  | .take n a => (evalA ρ a).take n
  | .drop n a => (evalA ρ a).drop n
  | .tag t pad a => .con t :: evalA ρ a ++ List.replicate pad (.con 0)

/-- The abstract value of an operation's answer: 64-bit addition and subtraction of a constant, the tests of x against a constant, and the
    conversion of a constant. Everything else is unknown. -/
def mopA : VIRL2.MOp → List AV → AV
  | .bin .add .w64, [.lin c, .con d] => .lin (c + d)
  | .bin .sub .w64, [.lin c, .con d] => .lin (c - d)
  | .ofInt .w64, [.con c] => .con c
  | .cmp .ule .w64, [.con a, .lin c] => if c = 0 then .rng false a.toNat (2 ^ 64) else .top
  | .cmp .ule .w64, [.lin c, .con a] => if c = 0 then .rng false 0 a.toNat else .top
  | .cmp .ult .w64, [.con a, .lin c] => if c = 0 then .rng false (a.toNat + 1) (2 ^ 64) else .top
  | .cmp .ult .w64, [.lin c, .con a] => if c = 0 then .rng true a.toNat (2 ^ 64) else .top
  | .cmp .eq .w64, [.lin c, .con a] => if c = 0 then .rng false a.toNat a.toNat else .top
  | .cmp .eq .w64, [.con a, .lin c] => if c = 0 then .rng false a.toNat a.toNat else .top
  | _, _ => .top

/-- The interval for x where a test on it came out as t. An empty interval is one with hi < lo. -/
def refine (t : Bool) : AV → Nat → Nat → Nat × Nat
  | .con c, lo, hi => if c = boolW t then (lo, hi) else (1, 0)
  | .rng n a b, lo, hi =>
    if (t ^^ n) = true then (max lo a, min hi b)
    else if a ≤ lo then (max lo (b + 1), hi)
    else if hi ≤ b then (lo, min hi (a - 1))
    else (lo, hi)
  | _, lo, hi => (lo, hi)

/-! ## The checker -/

/-- A label's claim: x is the argument's word number pos; with x in [lo, hi], every run costs at most a + b * x. -/
structure Ent where
  pos : Nat
  a : Nat
  b : Nat
  lo : Nat
  hi : Nat

/-- What does not change during a check: the table's length (a price depends on it), the dispatcher's index, the number of words of its argument,
    and the claims. -/
structure Par where
  nt : Nat
  idx : Nat
  n : Nat
  T : List Ent

/-- The dispatcher is called with label k and x + c, at the price s so far, inside a label whose claim is a + b * x: k's claim holds there, and fits. -/
def callOk (P : Par) (a b : Nat) (ws : List AV) (lo hi s : Nat) : Bool :=
  match av ws 0 with
  | .con k =>
    match P.T[k.toNat]? with
    | some e =>
      match av ws e.pos with
      | .lin c =>
        let d := (0 - c).toNat
        decide (ws.length = P.n) && decide (d ≤ lo) && decide (e.lo + d ≤ lo) && decide (hi ≤ e.hi + d) &&
          decide (s + e.a + e.b * (lo - d) ≤ a + b * lo) && decide (s + e.a + e.b * (hi - d) ≤ a + b * hi)
      | _ => false
    | none => false
  | _ => false

/-- Every run of c, with the words ρ, x in [lo, hi] and the price s so far, stays within a + b * x. -/
def chk (P : Par) (a b : Nat) : WCode → List AV → Nat → Nat → Nat → Bool
  | .ret o, _, lo, hi, s => decide (hi < lo) || decide (s + cost P.nt (.ret o) ≤ a + b * lo)
  | .letE c₁ c₂, ρ, lo, hi, s => decide (hi < lo) ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ a + b * lo) && chk P a b c₂ (evalA ρ o ++ ρ) lo hi (s + (7 + cost P.nt (.ret o)))
    | _ => false
  | .load off i c, ρ, lo, hi, s => decide (hi < lo) ||
    (decide (s + cost P.nt (.load off i c) ≤ a + b * lo) && chk P a b c (.top :: ρ) lo hi (s + cost P.nt (.load off i c)))
  | .store off i v c, ρ, lo, hi, s => decide (hi < lo) ||
    (decide (s + cost P.nt (.store off i v c) ≤ a + b * lo) && chk P a b c (.top :: .top :: ρ) lo hi (s + cost P.nt (.store off i v c)))
  | .app f x, ρ, lo, hi, s => decide (hi < lo) ||
    (decide (s + cost P.nt (.app f x) ≤ a + b * lo) &&
      (match av (evalA ρ f) 0 with
        | .con l => decide (l.toNat = P.idx)
        | _ => false) && callOk P a b (evalA ρ x) lo hi (s + cost P.nt (.app f x)))
  | .ite o c₁ c₂, ρ, lo, hi, s => decide (hi < lo) ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ a + b * lo) &&
      chk P a b c₁ ρ (refine true (av (evalA ρ o) 0) lo hi).1 (refine true (av (evalA ρ o) 0) lo hi).2 (s + cost P.nt (.ite o c₁ c₂)) &&
      chk P a b c₂ ρ (refine false (av (evalA ρ o) 0) lo hi).1 (refine false (av (evalA ρ o) 0) lo hi).2 (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _, _, _, _, _ => false
  | .mop q os c, ρ, lo, hi, s => decide (hi < lo) ||
    (decide (s + cost P.nt (.mop q os c) ≤ a + b * lo) &&
      chk P a b c (mopA q (evalA ρ (catOf os)) :: ρ) lo hi (s + cost P.nt (.mop q os c)))

/-- The dispatcher's words at label k: the label, x at its place, nothing known of the others; then its own index. -/
def entry (P : Par) (k pos : Nat) : List AV :=
  (List.range P.n).map (fun i => if i = 0 then .con (BitVec.ofNat 64 k) else if i = pos then .lin 0 else .top) ++ [.con (BitVec.ofNat 64 P.idx)]

/-- The checker accepts every label from k on. -/
def labels (P : Par) (body : WCode) : List Ent → Nat → Bool
  | [], _ => true
  | e :: es, k => chk P e.a e.b body (entry P k e.pos) e.lo e.hi 0 && labels P body es (k + 1)

/-! ## It is right -/

theorem holds_av {x : W} {l : List AV} {ws : List W} (h : List.Forall₂ (AV.Holds x) l ws) (i : Nat) {w : W} (hw : ws[i]? = some w) :
    (av l i).Holds x w := by
  induction h generalizing i with
  | nil => simp at hw
  | cons h1 _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw; exact h1
    | succ i => exact ih i (by simpa using hw)

theorem holds_head {x : W} {l : List AV} {w : W} (h : List.Forall₂ (AV.Holds x) l [w]) : (av l 0).Holds x w := holds_av h 0 rfl

theorem notA_sound {x w : W} {v : AV} (h : v.Holds x w) : (notA v).Holds x (1 - w) := by
  cases v with
  | con c => obtain rfl : w = c := h; rfl
  | rng n a b =>
    have h' : w = boolW (n ^^ decide (a ≤ x.toNat ∧ x.toNat ≤ b)) := h
    subst h'
    show _ = boolW (!n ^^ decide (a ≤ x.toNat ∧ x.toNat ≤ b))
    cases n <;> cases decide (a ≤ x.toNat ∧ x.toNat ≤ b) <;> rfl
  | _ => trivial

theorem arithA_sound {x a b : W} {op : AOp} {u v : AV} {ws : List W} (hu : u.Holds x a) (hv : v.Holds x b) (h : op.apply a b = .ok ws) :
    ∃ w, ws = [w] ∧ (arithA op u v).Holds x w := by
  have h1 : ∃ w, ws = [w] := by
    cases op <;> simp only [AOp.apply, VIRC.chk] at h <;> (try split at h) <;> simp only [WRes.ok.injEq, reduceCtorEq] at h <;> exact ⟨_, h.symm⟩
  obtain ⟨w, rfl⟩ := h1
  refine ⟨w, rfl, ?_⟩
  unfold arithA
  split
  · obtain rfl : a = _ := hu
    obtain rfl : b = _ := hv
    simp only [AOp.apply, WRes.ok.injEq, List.cons.injEq, and_true] at h
    exact h.symm
  · trivial

/-- **evalA_sound.** Where an operand has a value, its words are as the abstract ones say. -/
theorem evalA_sound {x : W} {ρA : List AV} {ρ : List W} (h : List.Forall₂ (AV.Holds x) ρA ρ) :
    ∀ (o : WOpd) {ws : List W}, evalW ρ o = .ok ws → List.Forall₂ (AV.Holds x) (evalA ρA o) ws
  | .slice off len, ws, he => by
    simp only [evalW] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact List.forall₂_take _ (List.forall₂_drop _ h)
    · cases he
  | .imm us, ws, he => by
    simp only [evalW, WRes.ok.injEq] at he; subst he
    simp only [evalA]
    induction us with
    | nil => exact .nil
    | cons u us ih => exact .cons rfl ih
  | .arith op a b, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    cases hb : evalW ρ b <;> simp only [hb, reduceCtorEq] at he
    rename_i xs ys
    split at he
    · rename_i p q
      obtain ⟨w, rfl, hw⟩ := arithA_sound (holds_head (evalA_sound h a ha)) (holds_head (evalA_sound h b hb)) he
      exact .cons hw .nil
    · cases he
  | .bnot a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact .cons (notA_sound (holds_head (evalA_sound h a ha))) .nil
    · cases he
  | .cat a b, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    cases hb : evalW ρ b <;> simp only [hb, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.rel_append (evalA_sound h a ha) (evalA_sound h b hb)
  | .take n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_take _ (evalA_sound h a ha)
  | .drop n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_drop _ (evalA_sound h a ha)
  | .tag t pad a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    refine List.rel_append (R := AV.Holds x) (.cons (show (AV.con t).Holds x t from rfl) (evalA_sound h a ha)) ?_
    induction pad with
    | zero => exact .nil
    | succ n ih => exact .cons rfl ih

theorem rng_holds {x : W} {n b : Bool} {a c : Nat} (h : b = (n ^^ decide (a ≤ x.toNat ∧ x.toNat ≤ c))) : (AV.rng n a c).Holds x (boolW b) :=
  congrArg boolW h

/-- **mopA_sound.** An operation's answer is as the abstract one says. -/
theorem mopA_sound {x : W} {q : VIRL2.MOp} {vs : List AV} {xs : List W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (h : List.Forall₂ (AV.Holds x) vs xs) (hd : decWL q.args xs = some cs) (hr : q.apply cs = some r) : (mopA q vs).Holds x (encW r) := by
  have hx := x.isLt
  have two : ∀ {u v : AV}, vs = [u, v] → q.args = [.bits .w64, .bits .w64] →
      ∃ y z : W, u.Holds x y ∧ v.Holds x z ∧ cs = [.bits .w64 y, .bits .w64 z] := by
    rintro u v rfl hq
    rw [hq] at hd
    cases h with
    | cons h1 h => cases h with
      | cons h2 h => cases h with
        | nil =>
          obtain ⟨y, z, he, rfl⟩ := decWL_bin hd
          simp only [List.cons.injEq, and_true] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨_, _, h1, h2, by
            show [VIRL2.Const.bits .w64 (BitVec.setWidth 64 _), VIRL2.Const.bits .w64 (BitVec.setWidth 64 _)] = _
            rw [BitVec.setWidth_eq, BitVec.setWidth_eq]⟩
  have hc0 : ∀ {c y : W}, c = 0 → (AV.lin c).Holds x y → y = x := by
    rintro c y rfl hy; exact (show y = x + 0 from hy).trans (BitVec.add_zero x)
  unfold mopA
  split
  · rename_i c d
    obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
    obtain rfl : y = x + c := h1
    obtain rfl : z = d := h2
    obtain rfl := Option.some.inj ((apply_bin .add .w64 (x + c) z).symm.trans hr)
    show BitVec.setWidth 64 ((x + c : W) + (z : W)) = x + (c + z)
    rw [BitVec.setWidth_eq, BitVec.add_assoc]
  · rename_i c d
    obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
    obtain rfl : y = x + c := h1
    obtain rfl : z = d := h2
    obtain rfl := Option.some.inj ((apply_bin .sub .w64 (x + c) z).symm.trans hr)
    show BitVec.setWidth 64 ((x + c : W) - (z : W)) = x + (c - z)
    rw [BitVec.setWidth_eq]; bv_omega
  · rename_i c
    cases h with
    | cons h1 h => cases h with
      | nil =>
        rename_i y
        obtain rfl : y = c := h1
        simp only [VIRL2.MOp.args, decWL, decW, Option.bind_some, Option.map_some, Option.some.injEq] at hd
        subst hd
        obtain rfl := Option.some.inj hr
        show BitVec.setWidth 64 (BitVec.ofInt 64 y.toInt) = y
        rw [BitVec.setWidth_eq, BitVec.ofInt_toInt]
  · split
    · rename_i a c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl := hc0 hc h2
      obtain rfl := Option.some.inj ((apply_cmp .ule .w64 y z).symm.trans hr)
      refine rng_holds ?_
      show BitVec.ule (y : W) (z : W) = _
      rw [BitVec.ule_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .ule .w64 y z).symm.trans hr)
      refine rng_holds ?_
      show BitVec.ule (y : W) (z : W) = _
      rw [BitVec.ule_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i a c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl := hc0 hc h2
      obtain rfl := Option.some.inj ((apply_cmp .ult .w64 y z).symm.trans hr)
      refine rng_holds ?_
      show BitVec.ult (y : W) (z : W) = _
      rw [BitVec.ult_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .ult .w64 y z).symm.trans hr)
      refine rng_holds ?_
      show BitVec.ult (y : W) (z : W) = _
      rw [BitVec.ult_eq_decide, Bool.true_xor, ← decide_not, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 y z).symm.trans hr)
      refine rng_holds ?_
      show decide ((y : W) = (z : W)) = _
      rw [Bool.false_xor, decide_eq_decide, ← BitVec.toNat_inj]; omega
    · trivial
  · split
    · rename_i a c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl := hc0 hc h2
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 y z).symm.trans hr)
      refine rng_holds ?_
      show decide ((y : W) = (z : W)) = _
      rw [Bool.false_xor, decide_eq_decide, ← BitVec.toNat_inj]; omega
    · trivial
  · trivial

theorem boolW_inj {a b : Bool} (h : boolW a = boolW b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Where a test came out as t, x is in the smaller interval. -/
theorem refine_sound {x : W} {t : Bool} {v : AV} {lo hi : Nat} (h : v.Holds x (boolW t)) (h1 : lo ≤ x.toNat) (h2 : x.toNat ≤ hi) :
    (refine t v lo hi).1 ≤ x.toNat ∧ x.toNat ≤ (refine t v lo hi).2 := by
  cases v with
  | con c =>
    have hc : c = boolW t := (show boolW t = c from h).symm
    simp only [refine, if_pos hc]; exact ⟨h1, h2⟩
  | rng n a b =>
    have hp : (t ^^ n) = decide (a ≤ x.toNat ∧ x.toNat ≤ b) := by
      have := boolW_inj (show boolW t = boolW (n ^^ decide (a ≤ x.toNat ∧ x.toNat ≤ b)) from h)
      rw [this]; cases n <;> simp
    simp only [refine]
    split
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      exact ⟨by simp only; omega, by simp only; omega⟩
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      split
      · exact ⟨by simp only; omega, h2⟩
      · split
        · exact ⟨h1, by simp only; omega⟩
        · exact ⟨h1, h2⟩
  | _ => exact ⟨h1, h2⟩

/-- Two lines: what holds at both ends of an interval holds inside it. -/
theorem line_le {s a' b' a b lo hi x d : Nat} (h1 : lo ≤ x) (h2 : x ≤ hi) (hd : d ≤ lo) (e1 : s + a' + b' * (lo - d) ≤ a + b * lo)
    (e2 : s + a' + b' * (hi - d) ≤ a + b * hi) : s + a' + b' * (x - d) ≤ a + b * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [show d + m - d = m by omega] at e1
  rw [show d + m + i + j - d = m + i + j by omega] at e2
  rw [show d + m + i - d = m + i by omega]
  simp only [Nat.mul_add] at e1 e2 ⊢
  rcases Nat.le_total b' b with h | h
  · have := Nat.mul_le_mul_right i h; omega
  · have := Nat.mul_le_mul_right j h; omega

/-- An accepted code's next step is paid for. -/
theorem chk_cost {P : Par} {a b : Nat} {c : WCode} {ρA : List AV} {lo hi s x : Nat} (h : chk P a b c ρA lo hi s = true) (h1 : lo ≤ x)
    (h2 : x ≤ hi) : s + cost P.nt c ≤ a + b * x := by
  have hx : b * lo ≤ b * x := Nat.mul_le_mul_left b h1
  have hn : ¬ hi < lo := by omega
  cases c with
  | case _ _ _ _ _ => simp [chk] at h
  | letE c₁ c₂ =>
    cases c₁ <;> simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | _ =>
    simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem callOk_spec {P : Par} {a b : Nat} {ws : List AV} {lo hi s : Nat} (h : callOk P a b ws lo hi s = true) :
    ∃ k c e, av ws 0 = .con k ∧ P.T[k.toNat]? = some e ∧ av ws e.pos = .lin c ∧ ws.length = P.n ∧ (0 - c).toNat ≤ lo ∧
      e.lo + (0 - c).toNat ≤ lo ∧ hi ≤ e.hi + (0 - c).toNat ∧ s + e.a + e.b * (lo - (0 - c).toNat) ≤ a + b * lo ∧
      s + e.a + e.b * (hi - (0 - c).toNat) ≤ a + b * hi := by
  unfold callOk at h
  split at h
  · rename_i k h0
    split at h
    · rename_i e he
      split at h
      · rename_i c hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h
        exact ⟨k, c, e, h0, he, hp, g1, g2, g3, g4, g5, g6⟩
      · cases h
    · cases h
  · cases h

/-- The words of a call of the dispatcher are as `entry` says, for the x of that call. -/
theorem entry_holds {P : Par} {pos : Nat} {x' k l : W} {ws : List W} (hn : ws.length = P.n) (h0 : ∀ w, ws[0]? = some w → w = k)
    (hp : ∀ w, ws[pos]? = some w → w = x') (hl : l.toNat = P.idx) : List.Forall₂ (AV.Holds x') (entry P k.toNat pos) (ws ++ [l]) := by
  refine List.rel_append ?_ (.cons ?_ .nil)
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [hn], fun i hi hi' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    split
    · rename_i h; subst h
      show _ = BitVec.ofNat 64 k.toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact h0 _ (List.getElem?_eq_getElem hi')
    · split
      · rename_i h; subst h
        show _ = x' + 0
        rw [hp _ (List.getElem?_eq_getElem hi')]; exact (BitVec.add_zero x').symm
      · trivial
  · show l = BitVec.ofNat 64 P.idx
    rw [← hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Runs -/

section
variable {tbl : Table}

theorem glue {nt : Nat} (hnt : tbl.length = nt) {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem} {W' W₁ : WSt × WMem}
    {s B : Nat} (hs : stepW tbl (.run c ρ k, m) = some W') (h : ∃ t, s + cost nt c + t ≤ B ∧ WC tbl t W' W₁) :
    ∃ t, s + t ≤ B ∧ WC tbl t (.run c ρ k, m) W₁ := by
  subst hnt
  obtain ⟨t, h1, h2⟩ := h; exact ⟨_, by omega, .step hs h2⟩

theorem ended {n : Nat} {W' W₁ : WSt × WMem} {s B : Nat} (hW : stepW tbl W' = none) (hr : WN tbl n W' W₁) (h : s ≤ B) :
    ∃ t, s + t ≤ B ∧ WC tbl t W' W₁ := by
  cases hr with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs _ => rw [hW] at hs; cases hs

/-- **chk_sound.** An accepted code's runs cost what the claim allows, if every label's code is accepted. -/
theorem chk_sound {P : Par} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : ∀ (k : Nat) (e : Ent), P.T[k]? = some e → chk P e.a e.b body (entry P k e.pos) e.lo e.hi 0 = true) :
    ∀ (N : Nat) {c : WCode} {ρA : List AV} {ρ : List W} {x : W} {lo hi s a b : Nat} {m : WMem} {W₁ : WSt × WMem},
      chk P a b c ρA lo hi s = true → List.Forall₂ (AV.Holds x) ρA ρ → lo ≤ x.toNat → x.toNat ≤ hi → WN tbl N (.run c ρ [], m) W₁ →
      ∃ t, s + t ≤ a + b * x.toNat ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c ρA ρ x lo hi s a b m W₁ hc hρ h1 h2 hr
  have hcost := chk_cost hc h1 h2
  have hn : ¬ hi < lo := by omega
  cases hr with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs hr =>
    rename_i n W'
    have hs0 := hs
    cases c with
    | ret o =>
      simp only [stepW] at hs
      cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        exact glue hnt hs0 (ended rfl hr hcost)
    | letE c₁ c₂ =>
      cases c₁ <;> simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hc
      rename_i o
      simp only [stepW, Option.some.injEq] at hs; subst hs
      have hx : b * lo ≤ b * x.toNat := Nat.mul_le_mul_left b h1
      have h7 : cost P.nt (.letE (.ret o) c₂) = 7 := rfl
      refine glue hnt hs0 ?_
      cases hr with
      | refl => exact ⟨0, by omega, .refl _⟩
      | step hs hr =>
        rename_i n W'
        have hs1 := hs
        simp only [stepW] at hs
        cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
        · refine glue hnt hs1 ?_
          have := ih n (by omega) hc.2 (List.rel_append (evalA_sound hρ o he) hρ) h1 h2 hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
    | load off i c =>
      simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first
        | exact glue hnt hs0 (ended rfl hr hcost)
        | exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial hρ) h1 h2 hr)
    | store off i v c =>
      simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first
        | exact glue hnt hs0 (ended rfl hr hcost)
        | exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial (.cons trivial hρ)) h1 h2 hr)
    | mop q os c =>
      simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW, evalWL_catOf] at hs
      cases he : evalW ρ (catOf os) with
      | bad => simp [he] at hs
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      | ok xs =>
        simp only [he] at hs
        cases hd : decWL q.args xs with
        | none => simp [hd] at hs
        | some cs =>
          simp only [hd] at hs
          cases ha : q.apply cs with
          | none => simp only [ha, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
          | some r =>
            simp only [ha, Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 (.cons (mopA_sound (evalA_sound hρ _ he) hd ha) hρ) h1 h2 hr)
    | case _ _ _ _ _ => simp [chk] at hc
    | ite o c₁ c₂ =>
      simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_head (evalA_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          obtain ⟨g1, g2⟩ := refine_sound (t := true) hw h1 h2
          exact glue hnt hs0 (ih n (by omega) hc.1.2 hρ g1 g2 hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            obtain ⟨g1, g2⟩ := refine_sound (t := false) hw h1 h2
            exact glue hnt hs0 (ih n (by omega) hc.2 hρ g1 g2 hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y =>
      simp only [chk, hn, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hl⟩, hcall⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i l ws hf hy
        have hlv := holds_head (evalA_sound hρ f hf)
        have hidx : l.toNat = P.idx := by
          split at hl
          · rename_i l' hl'
            rw [hl'] at hlv
            rw [show l = l' from hlv]; exact of_decide_eq_true hl
          · cases hl
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        have hws := evalA_sound hρ y hy
        obtain ⟨k, c, e, g0, ge, gp, gn, gd, glo, ghi, e1, e2⟩ := callOk_spec hcall
        have hx' : (x + c).toNat = x.toNat - (0 - c).toNat := by
          have hd : (0 - c).toNat ≤ x.toNat := by omega
          revert hd; bv_omega
        have hent : List.Forall₂ (AV.Holds (x + c)) (entry P k.toNat e.pos) (ws ++ [l]) :=
          entry_holds (by rw [← hws.length_eq]; exact gn)
            (fun w hw => by have := holds_av hws 0 hw; rw [g0] at this; exact this)
            (fun w hw => by have := holds_av hws e.pos hw; rw [gp] at this; exact this) hidx
        obtain ⟨t, t1, t2⟩ := ih n (by omega) (hT _ e ge) hent (by omega) (by omega) hr
        have hline := line_le h1 h2 gd e1 e2
        rw [hx'] at t1
        exact ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs

theorem labels_spec {P : Par} {body : WCode} : ∀ {es : List Ent} {k : Nat}, labels P body es k = true → ∀ (i : Nat) (e : Ent), es[i]? = some e →
    chk P e.a e.b body (entry P (k + i) e.pos) e.lo e.hi 0 = true
  | [], _, _, i, e, he => by simp at he
  | e₀ :: es, k, h, i, e, he => by
    simp only [labels, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; exact h.1
    | succ i =>
      have := labels_spec h.2 i e (by simpa using he)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

/-- **cheap_label.** If the checker accepts every label, then from label k, with x in its interval, every run costs at most a + b * x. -/
theorem cheap_label {P : Par} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labels P body P.T 0 = true) {k : Nat} {e : Ent} (he : P.T[k]? = some e) {x : W} {ρ : List W}
    (hρ : List.Forall₂ (AV.Holds x) (entry P k e.pos) ρ) (h1 : e.lo ≤ x.toNat) (h2 : x.toNat ≤ e.hi) (m : WMem) :
    Cheap tbl (e.a + e.b * x.toNat) (.run body ρ [], m) := by
  have hT' : ∀ (k : Nat) (e : Ent), P.T[k]? = some e → chk P e.a e.b body (entry P k e.pos) e.lo e.hi 0 = true :=
    fun k e he => by have := labels_spec hT k e he; rwa [Nat.zero_add] at this
  intro N W₁ hr
  obtain ⟨t, t1, t2⟩ := chk_sound hnt hbody hT' N (hT' k e he) hρ h1 h2 hr
  exact ⟨t, by omega, t2⟩

/-! ## The code before the first call -/

/-- Follow the main code to its call of the dispatcher: the price, the callee's word, the argument's words. No test is allowed on the way. -/
def lead (nt : Nat) : WCode → List AV → Nat → Option (Nat × List AV × List AV)
  | .letE c₁ c₂, ρ, s =>
    match c₁ with
    | .ret o => lead nt c₂ (evalA ρ o ++ ρ) (s + (7 + cost nt (.ret o)))
    | _ => none
  | .load off i c, ρ, s => lead nt c (.top :: ρ) (s + cost nt (.load off i c))
  | .mop q os c, ρ, s => lead nt c (mopA q (evalA ρ (catOf os)) :: ρ) (s + cost nt (.mop q os c))
  | .app f x, ρ, s => some (s + cost nt (.app f x), evalA ρ f, evalA ρ x)
  | _, _, _ => none

/-- The price of the main code, its first label, and the first x. Nothing is known of the n₀ words it starts with. -/
def start (P : Par) (main : WCode) (n₀ : Nat) : Option (Nat × Nat × W) :=
  match lead P.nt main (List.replicate n₀ .top) 0 with
  | some (s, f, ws) =>
    match av f 0, av ws 0 with
    | .con l, .con k =>
      match av ws ((P.T[k.toNat]?.map Ent.pos).getD 0) with
      | .con w => if l.toNat = P.idx ∧ ws.length = P.n then some (s, k.toNat, w) else none
      | _ => none
    | _, _ => none
  | none => none

theorem lead_mono {nt : Nat} {fA wsA : List AV} {s' : Nat} : ∀ (c : WCode) {ρA : List AV} {s : Nat}, lead nt c ρA s = some (s', fA, wsA) →
    s + cost nt c ≤ s'
  | .letE c₁ c₂, ρA, s, h => by
    cases c₁ <;> simp only [lead, reduceCtorEq] at h
    have := lead_mono c₂ h
    have h7 : cost nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | .load off i c, ρA, s, h => by simp only [lead] at h; have := lead_mono c h; omega
  | .mop q os c, ρA, s, h => by simp only [lead] at h; have := lead_mono c h; omega
  | .app f x, ρA, s, h => by simp only [lead, Option.some.injEq, Prod.mk.injEq] at h; omega
  | .ret _, _, _, h => by simp [lead] at h
  | .store _ _ _ _, _, _, h => by simp [lead] at h
  | .ite _ _ _, _, _, h => by simp [lead] at h
  | .case _ _ _ _ _, _, _, h => by simp [lead] at h

theorem lead_sound {P : Par} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body)) {x : W} {B s' : Nat}
    {fA wsA : List AV} (hf : ∀ l, List.Forall₂ (AV.Holds x) fA [l] → l.toNat = P.idx)
    (hB : ∀ ws l m, l.toNat = P.idx → List.Forall₂ (AV.Holds x) wsA ws → Cheap tbl B (.run body (ws ++ [l]) [], m)) :
    ∀ (c : WCode) {ρA : List AV} {ρ : List W} {s n : Nat} {m : WMem} {W₁ : WSt × WMem}, lead P.nt c ρA s = some (s', fA, wsA) →
      List.Forall₂ (AV.Holds x) ρA ρ → WN tbl n (.run c ρ [], m) W₁ → ∃ t, s + t ≤ s' + B ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro c
  induction c with
  | ret _ => intro _ _ _ _ _ _ h; simp [lead] at h
  | store _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [lead] at h
  | ite _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [lead] at h
  | case _ _ _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [lead] at h
  | letE c₁ c₂ _ ih =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := lead_mono _ h
    cases c₁ <;> simp only [lead, reduceCtorEq] at h
    rename_i o _
    have hc2 := lead_mono _ h
    have h7 : cost P.nt (.letE (.ret o) c₂) = 7 := rfl
    cases hr with
    | refl => exact ⟨0, by omega, .refl _⟩
    | step hs hr =>
      have hs0 := hs
      simp only [stepW, Option.some.injEq] at hs; subst hs
      refine glue hnt hs0 ?_
      cases hr with
      | refl => exact ⟨0, by omega, .refl _⟩
      | step hs hr =>
        have hs1 := hs
        simp only [stepW] at hs
        cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
        · refine glue hnt hs1 ?_
          have := ih h (List.rel_append (evalA_sound hρ o he) hρ) hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
  | load off i c ih =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := lead_mono _ h
    simp only [lead] at h
    cases hr with
    | refl => exact ⟨0, by omega, .refl _⟩
    | step hs hr =>
      have hs0 := hs
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first
        | exact glue hnt hs0 (ended rfl hr (by omega))
        | exact glue hnt hs0 (ih h (.cons trivial hρ) hr)
  | mop q os c ih =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := lead_mono _ h
    simp only [lead] at h
    cases hr with
    | refl => exact ⟨0, by omega, .refl _⟩
    | step hs hr =>
      have hs0 := hs
      simp only [stepW, evalWL_catOf] at hs
      cases he : evalW ρ (catOf os) with
      | bad => simp [he] at hs
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      | ok xs =>
        simp only [he] at hs
        cases hd : decWL q.args xs with
        | none => simp [hd] at hs
        | some cs =>
          simp only [hd] at hs
          cases ha : q.apply cs with
          | none => simp only [ha, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
          | some r =>
            simp only [ha, Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih h (.cons (mopA_sound (evalA_sound hρ _ he) hd ha) hρ) hr)
  | app f y =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := lead_mono _ h
    simp only [lead, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr with
    | refl => exact ⟨0, by omega, .refl _⟩
    | step hs hr =>
      have hs0 := hs
      simp only [stepW] at hs
      split at hs
      · rename_i l ws he hy
        have hidx := hf l (evalA_sound hρ f he)
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        obtain ⟨t, t1, t2⟩ := hB ws l m hidx (evalA_sound hρ y hy) _ _ hr
        exact glue hnt hs0 ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · cases hs

/-- **cheap_main.** The bound for a whole program: the main code's price, and the claim of its first label at its first x. -/
theorem cheap_main {P : Par} (hnt : tbl.length = P.nt) {body main : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labels P body P.T 0 = true) {n₀ s k : Nat} {w : W} (hstart : start P main n₀ = some (s, k, w)) {e : Ent} (he : P.T[k]? = some e)
    (h1 : e.lo ≤ w.toNat) (h2 : w.toNat ≤ e.hi) {ρ₀ : List W} (hn : ρ₀.length = n₀) (m : WMem) :
    Cheap tbl (s + (e.a + e.b * w.toNat)) (.run main ρ₀ [], m) := by
  unfold start at hstart
  split at hstart
  · rename_i s' fA wsA hl
    split at hstart
    · rename_i l k' hf h0
      split at hstart
      · rename_i w' hp
        split at hstart
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hstart
          obtain ⟨rfl, rfl, rfl⟩ := hstart
          rw [he] at hp
          simp only [Option.map_some, Option.getD_some] at hp
          intro N W₁ hr
          have hρ : List.Forall₂ (AV.Holds w') (List.replicate n₀ .top) ρ₀ := by
            subst hn
            clear hl hr
            induction ρ₀ with
            | nil => exact .nil
            | cons _ _ ih => exact .cons trivial ih
          obtain ⟨t, t1, t2⟩ := lead_sound hnt hbody (x := w') (B := e.a + e.b * w'.toNat)
            (fun l₁ h => by have := holds_av h 0 rfl; rw [hf] at this; rw [show l₁ = l from this]; exact hcond.1)
            (fun ws l₁ m hidx hws => cheap_label hnt hbody hT he
              (entry_holds (by rw [← hws.length_eq]; exact hcond.2)
                (fun w hw => by have := holds_av hws 0 hw; rw [h0] at this; exact this)
                (fun w hw => by have := holds_av hws e.pos hw; rw [hp] at this; exact this) hidx) h1 h2 m)
            main hl hρ hr
          exact ⟨t, by omega, t2⟩
        · cases hstart
      · cases hstart
    · cases hstart
  · cases hstart

end

end Brownfield.NS

#print axioms Brownfield.NS.chk_sound
#print axioms Brownfield.NS.cheap_main
