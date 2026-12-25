/-
  STATUS-vir row 996 (PREDICTIONS-STEPS-ADLER), step 1: StepsCheck.lean's checker for TWO words of the dispatcher's argument.
  GENERIC: names no program. StepsCheck.lean, StepsRun.lean and StepsMop.lean are used as they are; nothing is edited.
  StepsCheck follows one word x. A loop inside a loop counts a second word while the first stays the same (adler32_z's
  `do { DO16 } while (--n)`, with len constant), so a claim here is `a + rx * x + ry * y` on a BOX: an interval for each word.
  - an abstract word is nothing known; a constant; x or y plus a constant; the truth value of a test of x or of y;
  - new: a 32-bit add of a constant d < 2^32 to x or y itself (no offset), only where the box keeps the word below 2^32 and the sum
    wraps exactly once (2^32 <= its low end + d): then it is the word less 2^32 - d. And a 32-bit EQUALITY of a tracked word plus an
    offset (the word first) with a constant, where the box keeps the word at least the offset's size and its value below 2^32. That is
    what adler32_z needs: n is a 32-bit word, `--n` is compiled as an add of 4,294,967,295, and the loop tests n - 1 = 0. Any other
    32-bit add, a 32-bit subtraction, and the 32-bit order tests are unknown (top). `Par2.w32` turns both forms off;
  - new: a callee's word may be a constant (n := 347), and a claim whose rate on a word is 0 over the whole range takes ANY word
    there (`Par2.any` turns it off): a `while (len--)` exit hands on len - 1 = 2^64 - 1;
  - both sides are linear in x and y, so the four corners of the box decide (`nbox`, from `nseg`, StepsCheck's `line_le` in one word).
  `cheap_label2`: if it accepts every label, the claims hold. `cheap_main2`: then a bound for the whole program.
  It refuses what StepsCheck refuses. A refusal says nothing about the program.
-/
import Brownfield.StepsCheck

namespace Brownfield.NS2
open VIRC S3 K7 Brownfield.NS

/-! ## What is known of a word -/

/-- The two tracked words: `false` is x, `true` is y. -/
def pick (p : W × W) : Bool → W
  | true => p.2
  | false => p.1

def selN : Bool → Nat → Nat → Nat
  | true, _, y => y
  | false, x, _ => x

theorem pick_toNat (p : W × W) : ∀ j, (pick p j).toNat = selN j p.1.toNat p.2.toNat
  | true => rfl
  | false => rfl

/-- `top`: nothing. `con c`: it is c. `lin j c`: it is word j plus c. `rng j n a b`: it is the truth value of "a ≤ word j ≤ b", negated if n. -/
inductive AV2
  | top
  | con (c : W)
  | lin (j : Bool) (c : W)
  | rng (j : Bool) (n : Bool) (a b : Nat)

def AV2.Holds (p : W × W) : AV2 → W → Prop
  | .top, _ => True
  | .con c, w => w = c
  | .lin j c, w => w = pick p j + c
  | .rng j n a b, w => w = boolW (n ^^ decide (a ≤ (pick p j).toNat ∧ (pick p j).toNat ≤ b))

def av2 (l : List AV2) (i : Nat) : AV2 := l.getD i .top

def notA2 : AV2 → AV2
  | .con c => .con (1 - c)
  | .rng j n a b => .rng j (!n) a b
  | _ => .top

def arithA2 : AOp → AV2 → AV2 → AV2
  | .eq, .con a, .con b => .con (boolW (decide (a = b)))
  | _, _, _ => .top

def evalA2 (ρ : List AV2) : WOpd → List AV2
  | .slice off len => (ρ.drop off).take len
  | .imm ws => ws.map .con
  | .arith op a b => [arithA2 op (av2 (evalA2 ρ a) 0) (av2 (evalA2 ρ b) 0)]
  | .bnot a => [notA2 (av2 (evalA2 ρ a) 0)]
  | .cat a b => evalA2 ρ a ++ evalA2 ρ b
  | .take n a => (evalA2 ρ a).take n
  | .drop n a => (evalA2 ρ a).drop n
  | .tag t pad a => .con t :: evalA2 ρ a ++ List.replicate pad (.con 0)

/-! ## The box -/

/-- An interval for x and one for y. It is empty when one of them is. -/
structure Box where
  xl : Nat
  xh : Nat
  yl : Nat
  yh : Nat

def Box.lo (B : Box) : Bool → Nat
  | true => B.yl
  | false => B.xl

def Box.hi (B : Box) : Bool → Nat
  | true => B.yh
  | false => B.xh

def Box.set (B : Box) : Bool → Nat → Nat → Box
  | true, l, h => ⟨B.xl, B.xh, l, h⟩
  | false, l, h => ⟨l, h, B.yl, B.yh⟩

def Box.empty (B : Box) : Bool := decide (B.xh < B.xl) || decide (B.yh < B.yl)

abbrev Box.In (B : Box) (p : W × W) : Prop := B.xl ≤ p.1.toNat ∧ p.1.toNat ≤ B.xh ∧ B.yl ≤ p.2.toNat ∧ p.2.toNat ≤ B.yh

/-- Every pair of words. -/
def full : Box := ⟨0, 2 ^ 64, 0, 2 ^ 64⟩

/-- The price of a claim at the box's low corner. -/
def low (a rx ry : Nat) (B : Box) : Nat := a + rx * B.xl + ry * B.yl

theorem full_in (p : W × W) : full.In p := ⟨Nat.zero_le _, Nat.le_of_lt p.1.isLt, Nat.zero_le _, Nat.le_of_lt p.2.isLt⟩

theorem Box.in_lo {B : Box} {p : W × W} (h : B.In p) (j : Bool) : B.lo j ≤ (pick p j).toNat := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases j
  · exact h1
  · exact h3

theorem Box.in_hi {B : Box} {p : W × W} (h : B.In p) (j : Bool) : (pick p j).toNat ≤ B.hi j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases j
  · exact h2
  · exact h4

theorem Box.set_in {B : Box} {p : W × W} {j : Bool} {l h : Nat} (hB : B.In p) (h1 : l ≤ (pick p j).toNat) (h2 : (pick p j).toNat ≤ h) :
    (B.set j l h).In p := by
  obtain ⟨b1, b2, b3, b4⟩ := hB
  cases j
  · exact ⟨h1, h2, b3, b4⟩
  · exact ⟨b1, b2, h1, h2⟩

theorem Box.not_empty {B : Box} {p : W × W} (h : B.In p) : B.empty = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 : ¬ B.xh < B.xl := by omega
  have a2 : ¬ B.yh < B.yl := by omega
  simp only [Box.empty, a1, a2, decide_false, Bool.or_false]

theorem low_le {a rx ry : Nat} {B : Box} {p : W × W} (h : B.In p) : low a rx ry B ≤ a + rx * p.1.toNat + ry * p.2.toNat := by
  obtain ⟨h1, -, h3, -⟩ := h
  have := Nat.mul_le_mul_left rx h1
  have := Nat.mul_le_mul_left ry h3
  unfold low; omega

/-! ## Operations and tests -/

/-- The abstract value of an operation's answer: StepsCheck's forms on either word, and (if `w32`) a 32-bit add of a constant to a tracked
    word itself where the sum wraps exactly once on the box, and a 32-bit equality of a tracked word plus an offset with a constant where
    the box keeps it in [the offset's size, 2^32 + that size). Everything else is unknown. -/
def mopA2 (w32 : Bool) (B : Box) : VIRL2.MOp → List AV2 → AV2
  | .bin .add .w64, [.lin j c, .con d] => .lin j (c + d)
  | .bin .sub .w64, [.lin j c, .con d] => .lin j (c - d)
  | .ofInt .w64, [.con c] => .con c
  | .cmp .ule .w64, [.con a, .lin j c] => if c = 0 then .rng j false a.toNat (2 ^ 64) else .top
  | .cmp .ule .w64, [.lin j c, .con a] => if c = 0 then .rng j false 0 a.toNat else .top
  | .cmp .ult .w64, [.con a, .lin j c] => if c = 0 then .rng j false (a.toNat + 1) (2 ^ 64) else .top
  | .cmp .ult .w64, [.lin j c, .con a] => if c = 0 then .rng j true a.toNat (2 ^ 64) else .top
  | .cmp .eq .w64, [.lin j c, .con a] => if c = 0 then .rng j false a.toNat a.toNat else .top
  | .cmp .eq .w64, [.con a, .lin j c] => if c = 0 then .rng j false a.toNat a.toNat else .top
  | .bin .add .w32, [.lin j c, .con d] =>
    if w32 = true ∧ c = 0 ∧ d.toNat < 2 ^ 32 ∧ B.hi j < 2 ^ 32 ∧ 2 ^ 32 ≤ B.lo j + d.toNat then .lin j (d - BitVec.ofNat 64 (2 ^ 32))
    else .top
  | .cmp .eq .w32, [.lin j c, .con a] =>
    if w32 = true ∧ (0 - c).toNat ≤ B.lo j ∧ B.hi j < 2 ^ 32 + (0 - c).toNat ∧ a.toNat < 2 ^ 32 then
      .rng j false (a.toNat + (0 - c).toNat) (a.toNat + (0 - c).toNat)
    else .top
  | _, _ => .top

/-- The box where a test came out as t. An empty box is one with hi < lo. -/
def refine2 (t : Bool) (v : AV2) (B : Box) : Box :=
  match v with
  | .con c => if c = boolW t then B else B.set false 1 0
  | .rng j n a b =>
    if (t ^^ n) = true then B.set j (max (B.lo j) a) (min (B.hi j) b)
    else if a ≤ B.lo j then B.set j (max (B.lo j) (b + 1)) (B.hi j)
    else if B.hi j ≤ b then B.set j (B.lo j) (min (B.hi j) (a - 1))
    else B
  | _ => B

/-! ## The checker -/

/-- A label's claim: x is the argument's word number px, y its word py; with (x, y) in the box B, every run costs at most
    a + rx * x + ry * y. A claim on one word gives the other a rate of 0 over the whole range (py = px will do). -/
structure Ent2 where
  px : Nat
  py : Nat
  a : Nat
  rx : Nat
  ry : Nat
  B : Box

def Ent2.rate (e : Ent2) : Bool → Nat
  | true => e.ry
  | false => e.rx

/-- What does not change during a check: StepsCheck's four, and the two new forms, which can be turned off. -/
structure Par2 where
  nt : Nat
  idx : Nat
  n : Nat
  T : List Ent2
  w32 : Bool
  any : Bool

/-- Word j of a claim takes any word: its rate is 0 and its interval is every word. -/
def Ent2.free (e : Ent2) (j : Bool) : Bool := decide (e.rate j = 0) && decide (e.B.lo j = 0) && decide (2 ^ 64 ≤ e.B.hi j)

/-- The value that a callee's word takes at the caller's (x, y): a tracked word less d, or a constant. -/
def cval : AV2 → Nat → Nat → Nat
  | .lin j c, x, y => selN j x y - (0 - c).toNat
  | .con w, _, _ => w.toNat
  | _, _, _ => 0

/-- On the caller's box B, v lands in [l, h]: a tracked word less d (d ≤ its low end), or a constant. -/
def coordOk (v : AV2) (B : Box) (l h : Nat) : Bool :=
  match v with
  | .lin j c => decide ((0 - c).toNat ≤ B.lo j) && decide (l + (0 - c).toNat ≤ B.lo j) && decide (B.hi j ≤ h + (0 - c).toNat)
  | .con w => decide (l ≤ w.toNat) && decide (w.toNat ≤ h)
  | _ => false

/-- At the caller's corner (X, Y), the callee's claim and the price so far fit in the caller's claim. -/
def fits (e : Ent2) (vx vy : AV2) (a rx ry s X Y : Nat) : Bool :=
  decide (s + e.a + e.rx * cval vx X Y + e.ry * cval vy X Y ≤ a + rx * X + ry * Y)

/-- The dispatcher is called with label k, at the price s so far, inside a label whose claim is a + rx * x + ry * y on B: k's claim
    holds there (each of its words is free, or lands in its interval), and fits at the four corners. -/
def callOk2 (P : Par2) (a rx ry : Nat) (ws : List AV2) (B : Box) (s : Nat) : Bool :=
  match av2 ws 0 with
  | .con k =>
    match P.T[k.toNat]? with
    | some e =>
      decide (ws.length = P.n) &&
        ((P.any && e.free false) || coordOk (av2 ws e.px) B e.B.xl e.B.xh) &&
        ((P.any && e.free true) || coordOk (av2 ws e.py) B e.B.yl e.B.yh) &&
        fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xl B.yl && fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xl B.yh &&
        fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xh B.yl && fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xh B.yh
    | none => false
  | _ => false

/-- Every run of c, with the words ρ, (x, y) in B and the price s so far, stays within a + rx * x + ry * y. -/
def chk2 (P : Par2) (a rx ry : Nat) : WCode → List AV2 → Box → Nat → Bool
  | .ret o, _, B, s => B.empty || decide (s + cost P.nt (.ret o) ≤ low a rx ry B)
  | .letE c₁ c₂, ρ, B, s => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx ry B) &&
        chk2 P a rx ry c₂ (evalA2 ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => false
  | .load off i c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx ry B) && chk2 P a rx ry c (.top :: ρ) B (s + cost P.nt (.load off i c)))
  | .store off i v c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx ry B) &&
      chk2 P a rx ry c (.top :: .top :: ρ) B (s + cost P.nt (.store off i v c)))
  | .app f x, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.app f x) ≤ low a rx ry B) &&
      (match av2 (evalA2 ρ f) 0 with
        | .con l => decide (l.toNat = P.idx)
        | _ => false) && callOk2 P a rx ry (evalA2 ρ x) B (s + cost P.nt (.app f x)))
  | .ite o c₁ c₂, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx ry B) &&
      chk2 P a rx ry c₁ ρ (refine2 true (av2 (evalA2 ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)) &&
      chk2 P a rx ry c₂ ρ (refine2 false (av2 (evalA2 ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _, _, _, _ => false
  | .mop q os c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx ry B) &&
      chk2 P a rx ry c (mopA2 P.w32 B q (evalA2 ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))

/-- The dispatcher's words at label k: the label, x and y at their places, nothing known of the others; then its own index. -/
def entry2 (P : Par2) (k : Nat) (e : Ent2) : List AV2 :=
  (List.range P.n).map (fun i => if i = 0 then .con (BitVec.ofNat 64 k) else if i = e.px then .lin false 0
    else if i = e.py then .lin true 0 else .top) ++ [.con (BitVec.ofNat 64 P.idx)]

/-- The checker accepts every label from k on. -/
def labels2 (P : Par2) (body : WCode) : List Ent2 → Nat → Bool
  | [], _ => true
  | e :: es, k => chk2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 && labels2 P body es (k + 1)

/-- The labels from k on that the checker does not accept: the controls name them. -/
def refused2 (P : Par2) (body : WCode) : List Ent2 → Nat → List Nat
  | [], _ => []
  | e :: es, k => (if chk2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 then [] else [k]) ++ refused2 P body es (k + 1)

/-! ## It is right -/

theorem holds_av2 {p : W × W} {l : List AV2} {ws : List W} (h : List.Forall₂ (AV2.Holds p) l ws) (i : Nat) {w : W} (hw : ws[i]? = some w) :
    (av2 l i).Holds p w := by
  induction h generalizing i with
  | nil => simp at hw
  | cons h1 _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw; exact h1
    | succ i => exact ih i (by simpa using hw)

theorem holds_head2 {p : W × W} {l : List AV2} {w : W} (h : List.Forall₂ (AV2.Holds p) l [w]) : (av2 l 0).Holds p w := holds_av2 h 0 rfl

theorem notA2_sound {p : W × W} {w : W} {v : AV2} (h : v.Holds p w) : (notA2 v).Holds p (1 - w) := by
  cases v with
  | con c => obtain rfl : w = c := h; rfl
  | rng j n a b =>
    have h' : w = boolW (n ^^ decide (a ≤ (pick p j).toNat ∧ (pick p j).toNat ≤ b)) := h
    subst h'
    show _ = boolW (!n ^^ decide (a ≤ (pick p j).toNat ∧ (pick p j).toNat ≤ b))
    cases n <;> cases decide (a ≤ (pick p j).toNat ∧ (pick p j).toNat ≤ b) <;> rfl
  | _ => trivial

theorem arithA2_sound {p : W × W} {a b : W} {op : AOp} {u v : AV2} {ws : List W} (hu : u.Holds p a) (hv : v.Holds p b)
    (h : op.apply a b = .ok ws) : ∃ w, ws = [w] ∧ (arithA2 op u v).Holds p w := by
  have h1 : ∃ w, ws = [w] := by
    cases op <;> simp only [AOp.apply, VIRC.chk] at h <;> (try split at h) <;> simp only [WRes.ok.injEq, reduceCtorEq] at h <;> exact ⟨_, h.symm⟩
  obtain ⟨w, rfl⟩ := h1
  refine ⟨w, rfl, ?_⟩
  unfold arithA2
  split
  · obtain rfl : a = _ := hu
    obtain rfl : b = _ := hv
    simp only [AOp.apply, WRes.ok.injEq, List.cons.injEq, and_true] at h
    exact h.symm
  · trivial

/-- **evalA2_sound.** Where an operand has a value, its words are as the abstract ones say. -/
theorem evalA2_sound {p : W × W} {ρA : List AV2} {ρ : List W} (h : List.Forall₂ (AV2.Holds p) ρA ρ) :
    ∀ (o : WOpd) {ws : List W}, evalW ρ o = .ok ws → List.Forall₂ (AV2.Holds p) (evalA2 ρA o) ws
  | .slice off len, ws, he => by
    simp only [evalW] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact List.forall₂_take _ (List.forall₂_drop _ h)
    · cases he
  | .imm us, ws, he => by
    simp only [evalW, WRes.ok.injEq] at he; subst he
    simp only [evalA2]
    induction us with
    | nil => exact .nil
    | cons u us ih => exact .cons rfl ih
  | .arith op a b, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    cases hb : evalW ρ b <;> simp only [hb, reduceCtorEq] at he
    rename_i xs ys
    split at he
    · rename_i q r
      obtain ⟨w, rfl, hw⟩ := arithA2_sound (holds_head2 (evalA2_sound h a ha)) (holds_head2 (evalA2_sound h b hb)) he
      exact .cons hw .nil
    · cases he
  | .bnot a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact .cons (notA2_sound (holds_head2 (evalA2_sound h a ha))) .nil
    · cases he
  | .cat a b, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    cases hb : evalW ρ b <;> simp only [hb, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.rel_append (evalA2_sound h a ha) (evalA2_sound h b hb)
  | .take n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_take _ (evalA2_sound h a ha)
  | .drop n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_drop _ (evalA2_sound h a ha)
  | .tag t pad a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    refine List.rel_append (R := AV2.Holds p) (.cons (show (AV2.con t).Holds p t from rfl) (evalA2_sound h a ha)) ?_
    induction pad with
    | zero => exact .nil
    | succ n ih => exact .cons rfl ih

theorem rng_holds2 {p : W × W} {j n b : Bool} {a c : Nat} (h : b = (n ^^ decide (a ≤ (pick p j).toNat ∧ (pick p j).toNat ≤ c))) :
    (AV2.rng j n a c).Holds p (boolW b) :=
  congrArg boolW h

/-- **mopA2_sound.** An operation's answer is as the abstract one says, when (x, y) is in the box. -/
theorem mopA2_sound {p : W × W} {w32 : Bool} {B : Box} {q : VIRL2.MOp} {vs : List AV2} {xs : List W} {cs : List VIRL2.Const}
    {r : VIRL2.Const} (h : List.Forall₂ (AV2.Holds p) vs xs) (hd : decWL q.args xs = some cs) (hr : q.apply cs = some r)
    (hB : B.In p) : (mopA2 w32 B q vs).Holds p (encW r) := by
  have two : ∀ {u v : AV2}, vs = [u, v] → q.args = [.bits .w64, .bits .w64] →
      ∃ y z : W, u.Holds p y ∧ v.Holds p z ∧ cs = [.bits .w64 y, .bits .w64 z] := by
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
  have two32 : ∀ {u v : AV2}, vs = [u, v] → q.args = [.bits .w32, .bits .w32] →
      ∃ y z : W, u.Holds p y ∧ v.Holds p z ∧
        cs = [.bits .w32 (y.setWidth VIRL2.Width.w32.n), .bits .w32 (z.setWidth VIRL2.Width.w32.n)] := by
    rintro u v rfl hq
    rw [hq] at hd
    cases h with
    | cons h1 h => cases h with
      | cons h2 h => cases h with
        | nil =>
          obtain ⟨y, z, he, rfl⟩ := decWL_bin hd
          simp only [List.cons.injEq, and_true] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨_, _, h1, h2, rfl⟩
  have hc0 : ∀ {j : Bool} {c y : W}, c = 0 → (AV2.lin j c).Holds p y → y = pick p j := by
    rintro j c y rfl hy; exact (show y = pick p j + 0 from hy).trans (BitVec.add_zero _)
  unfold mopA2
  split
  · rename_i j c d
    obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
    obtain rfl : y = pick p j + c := h1
    obtain rfl : z = d := h2
    obtain rfl := Option.some.inj ((apply_bin .add .w64 _ _).symm.trans hr)
    show BitVec.setWidth 64 ((pick p j + c : W) + (z : W)) = pick p j + (c + z)
    rw [BitVec.setWidth_eq, BitVec.add_assoc]
  · rename_i j c d
    obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
    obtain rfl : y = pick p j + c := h1
    obtain rfl : z = d := h2
    obtain rfl := Option.some.inj ((apply_bin .sub .w64 _ _).symm.trans hr)
    show BitVec.setWidth 64 ((pick p j + c : W) - (z : W)) = pick p j + (c - z)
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
    · rename_i a j c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl := hc0 hc h2
      obtain rfl := Option.some.inj ((apply_cmp .ule .w64 _ _).symm.trans hr)
      have hx := (pick p j).isLt
      refine rng_holds2 ?_
      show BitVec.ule (y : W) (pick p j : W) = _
      rw [BitVec.ule_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i j c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .ule .w64 _ _).symm.trans hr)
      have hx := (pick p j).isLt
      refine rng_holds2 ?_
      show BitVec.ule (pick p j : W) (z : W) = _
      rw [BitVec.ule_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i a j c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl := hc0 hc h2
      obtain rfl := Option.some.inj ((apply_cmp .ult .w64 _ _).symm.trans hr)
      have hx := (pick p j).isLt
      refine rng_holds2 ?_
      show BitVec.ult (y : W) (pick p j : W) = _
      rw [BitVec.ult_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i j c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .ult .w64 _ _).symm.trans hr)
      have hx := (pick p j).isLt
      refine rng_holds2 ?_
      show BitVec.ult (pick p j : W) (z : W) = _
      rw [BitVec.ult_eq_decide, Bool.true_xor, ← decide_not, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i j c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 _ _).symm.trans hr)
      have hx := (pick p j).isLt
      refine rng_holds2 ?_
      show decide ((pick p j : W) = (z : W)) = _
      rw [Bool.false_xor, decide_eq_decide, ← BitVec.toNat_inj]; omega
    · trivial
  · split
    · rename_i a j c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl := hc0 hc h2
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 _ _).symm.trans hr)
      have hx := (pick p j).isLt
      refine rng_holds2 ?_
      show decide ((y : W) = (pick p j : W)) = _
      rw [Bool.false_xor, decide_eq_decide, ← BitVec.toNat_inj]; omega
    · trivial
  · split
    · rename_i j c d hcond
      obtain ⟨-, rfl, hd32, hhi, hlo⟩ := hcond
      obtain ⟨y, z, h1, h2, rfl⟩ := two32 rfl rfl
      obtain rfl := hc0 rfl h1
      obtain rfl : z = d := h2
      obtain rfl := Option.some.inj ((apply_bin .add .w32 _ _).symm.trans hr)
      have g1 := Box.in_lo hB j
      have g2 := Box.in_hi hB j
      show BitVec.setWidth 64 ((BitVec.setWidth 32 (pick p j) : BitVec 32) + (BitVec.setWidth 32 z : BitVec 32)) =
        pick p j + (z - BitVec.ofNat 64 (2 ^ 32))
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · trivial
  · split
    · rename_i j c a hcond
      obtain ⟨-, hd0, hhi, ha⟩ := hcond
      obtain ⟨y, z, h1, h2, rfl⟩ := two32 rfl rfl
      obtain rfl : y = pick p j + c := h1
      obtain rfl : z = a := h2
      obtain rfl := Option.some.inj ((apply_cmp .eq .w32 _ _).symm.trans hr)
      have g1 := Box.in_lo hB j
      have g2 := Box.in_hi hB j
      have hy : (pick p j + c).toNat = (pick p j).toNat - (0 - c).toNat := by
        have : (0 - c).toNat ≤ (pick p j).toNat := by omega
        revert this; bv_omega
      refine rng_holds2 ?_
      show decide ((BitVec.setWidth 32 (pick p j + c) : BitVec 32) = (BitVec.setWidth 32 z : BitVec 32)) = _
      rw [Bool.false_xor, decide_eq_decide, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hy]
      omega
    · trivial
  · trivial

/-- Where a test came out as t, (x, y) is in the smaller box. -/
theorem refine2_sound {p : W × W} {t : Bool} {v : AV2} {B : Box} (h : v.Holds p (boolW t)) (hB : B.In p) : (refine2 t v B).In p := by
  cases v with
  | con c =>
    have hc : c = boolW t := (show boolW t = c from h).symm
    simp only [refine2, if_pos hc]; exact hB
  | rng j n a b =>
    have hp : (t ^^ n) = decide (a ≤ (pick p j).toNat ∧ (pick p j).toNat ≤ b) := by
      have := boolW_inj (show boolW t = boolW (n ^^ decide (a ≤ (pick p j).toNat ∧ (pick p j).toNat ≤ b)) from h)
      rw [this]; cases n <;> simp
    have g1 := Box.in_lo hB j
    have g2 := Box.in_hi hB j
    simp only [refine2]
    split
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      exact Box.set_in hB (by omega) (by omega)
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      split
      · exact Box.set_in hB (by omega) (by omega)
      · split
        · exact Box.set_in hB (by omega) (by omega)
        · exact hB
  | _ => exact hB

/-! ## The four corners decide -/

/-- Two lines: what holds at both ends of an interval holds inside it (StepsCheck's `line_le`, with no offset). -/
theorem nseg {g u f r l h X : Nat} (h1 : g + u * l ≤ f + r * l) (h2 : g + u * h ≤ f + r * h) (hl : l ≤ X) (hh : X ≤ h) :
    g + u * X ≤ f + r * X := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hh
  simp only [Nat.mul_add] at h1 h2 ⊢
  rcases Nat.le_total u r with hc | hc
  · have := Nat.mul_le_mul_right i hc; omega
  · have := Nat.mul_le_mul_right j hc; omega

/-- Two planes: what holds at the four corners of a box holds inside it. -/
theorem nbox {g u v f r q xl xh yl yh X Y : Nat} (c1 : g + u * xl + v * yl ≤ f + r * xl + q * yl)
    (c2 : g + u * xl + v * yh ≤ f + r * xl + q * yh) (c3 : g + u * xh + v * yl ≤ f + r * xh + q * yl)
    (c4 : g + u * xh + v * yh ≤ f + r * xh + q * yh) (hx1 : xl ≤ X) (hx2 : X ≤ xh) (hy1 : yl ≤ Y) (hy2 : Y ≤ yh) :
    g + u * X + v * Y ≤ f + r * X + q * Y := by
  have e1 : (g + u * xl) + v * Y ≤ (f + r * xl) + q * Y := nseg c1 c2 hy1 hy2
  have e2 : (g + u * xh) + v * Y ≤ (f + r * xh) + q * Y := nseg c3 c4 hy1 hy2
  have e3 : (g + v * Y) + u * X ≤ (f + q * Y) + r * X := nseg (by omega) (by omega) hx1 hx2
  omega

/-- On the box, a callee's word times its rate is linear in x and y, once a constant δ is added. -/
theorem term_form {any : Bool} {e : Ent2} {j : Bool} {v : AV2} {B : Box}
    (hok : ((any && e.free j) || coordOk v B (e.B.lo j) (e.B.hi j)) = true) :
    ∃ κ μ ν δ : Nat, ∀ X Y, B.xl ≤ X → B.yl ≤ Y → e.rate j * cval v X Y + δ = κ + μ * X + ν * Y := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with ⟨-, hf⟩ | hc
  · simp only [Ent2.free, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨0, 0, 0, 0, fun X Y _ _ => by rw [hf.1.1]; simp⟩
  · cases v with
    | lin j' c =>
      simp only [coordOk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hd, -⟩, -⟩ := hc
      cases j'
      · refine ⟨0, e.rate j, 0, e.rate j * (0 - c).toNat, fun X Y hX _ => ?_⟩
        have : (0 - c).toNat ≤ X := by simp only [Box.lo] at hd; omega
        simp only [cval, selN]
        rw [← Nat.mul_add, Nat.sub_add_cancel this]; omega
      · refine ⟨0, 0, e.rate j, e.rate j * (0 - c).toNat, fun X Y _ hY => ?_⟩
        have : (0 - c).toNat ≤ Y := by simp only [Box.lo] at hd; omega
        simp only [cval, selN]
        rw [← Nat.mul_add, Nat.sub_add_cancel this]; omega
    | con w =>
      exact ⟨e.rate j * w.toNat, 0, 0, 0, fun X Y _ _ => by simp [cval]⟩
    | _ => simp [coordOk] at hc

theorem fits_inside {any : Bool} {e : Ent2} {vx vy : AV2} {a rx ry s : Nat} {B : Box}
    (hx : ((any && e.free false) || coordOk vx B (e.B.lo false) (e.B.hi false)) = true)
    (hy : ((any && e.free true) || coordOk vy B (e.B.lo true) (e.B.hi true)) = true)
    (c1 : fits e vx vy a rx ry s B.xl B.yl = true) (c2 : fits e vx vy a rx ry s B.xl B.yh = true)
    (c3 : fits e vx vy a rx ry s B.xh B.yl = true) (c4 : fits e vx vy a rx ry s B.xh B.yh = true)
    {X Y : Nat} (hX1 : B.xl ≤ X) (hX2 : X ≤ B.xh) (hY1 : B.yl ≤ Y) (hY2 : Y ≤ B.yh) :
    s + e.a + e.rx * cval vx X Y + e.ry * cval vy X Y ≤ a + rx * X + ry * Y := by
  obtain ⟨κ1, μ1, ν1, δ1, f1⟩ := term_form hx
  obtain ⟨κ2, μ2, ν2, δ2, f2⟩ := term_form hy
  have hf : ∀ X Y, B.xl ≤ X → B.yl ≤ Y →
      e.rx * cval vx X Y + e.ry * cval vy X Y + (δ1 + δ2) = (κ1 + κ2) + (μ1 + μ2) * X + (ν1 + ν2) * Y := by
    intro X Y hX hY
    have g1 := f1 X Y hX hY
    have g2 := f2 X Y hX hY
    simp only [Ent2.rate] at g1 g2
    rw [Nat.add_mul, Nat.add_mul]; omega
  simp only [fits, decide_eq_true_eq] at c1 c2 c3 c4
  have k1 := hf B.xl B.yl (Nat.le_refl _) (Nat.le_refl _)
  have k2 := hf B.xl B.yh (Nat.le_refl _) (by omega)
  have k3 := hf B.xh B.yl (by omega) (Nat.le_refl _)
  have k4 := hf B.xh B.yh (by omega) (by omega)
  have k0 := hf X Y hX1 hY1
  have := nbox (g := s + e.a + (κ1 + κ2)) (u := μ1 + μ2) (v := ν1 + ν2) (f := a + (δ1 + δ2)) (r := rx) (q := ry)
    (by omega) (by omega) (by omega) (by omega) hX1 hX2 hY1 hY2
  omega

/-- A callee's word: the word in the call at its place (if any) is w', w' is in the callee's interval, and its price is cval's. -/
theorem coord_val {any : Bool} {e : Ent2} {j : Bool} {v : AV2} {B : Box} {p : W × W} {ws : List W} {pos : Nat}
    (hok : ((any && e.free j) || coordOk v B (e.B.lo j) (e.B.hi j)) = true) (hB : B.In p)
    (hv : ∀ w, ws[pos]? = some w → v.Holds p w) :
    ∃ w' : W, (∀ w, ws[pos]? = some w → w = w') ∧ e.B.lo j ≤ w'.toNat ∧ w'.toNat ≤ e.B.hi j ∧
      e.rate j * w'.toNat = e.rate j * cval v p.1.toNat p.2.toNat := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with ⟨-, hf⟩ | hc
  · simp only [Ent2.free, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hr, hl⟩, hh⟩ := hf
    have hlt := (ws[pos]?.getD 0).isLt
    refine ⟨ws[pos]?.getD 0, fun w hw => by simp [hw], by omega, by omega, by rw [hr]; simp⟩
  · cases v with
    | lin j' c =>
      simp only [coordOk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hd, h1⟩, h2⟩ := hc
      have g1 := Box.in_lo hB j'
      have g2 := Box.in_hi hB j'
      have hx' : (pick p j' + c).toNat = (pick p j').toNat - (0 - c).toNat := by
        have : (0 - c).toNat ≤ (pick p j').toNat := by omega
        revert this; bv_omega
      refine ⟨pick p j' + c, fun w hw => hv w hw, by omega, by omega, ?_⟩
      rw [hx', pick_toNat, cval]
    | con w0 =>
      simp only [coordOk, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨w0, fun w hw => hv w hw, hc.1, hc.2, rfl⟩
    | _ => simp [coordOk] at hc

theorem chk2_cost {P : Par2} {a rx ry : Nat} {c : WCode} {ρA : List AV2} {B : Box} {s : Nat} {p : W × W}
    (h : chk2 P a rx ry c ρA B s = true) (hB : B.In p) : s + cost P.nt c ≤ a + rx * p.1.toNat + ry * p.2.toNat := by
  have hx := low_le (a := a) (rx := rx) (ry := ry) hB
  have hn := Box.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chk2] at h
  | letE c₁ c₂ =>
    cases c₁ <;> simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | _ =>
    simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem callOk2_spec {P : Par2} {a rx ry : Nat} {ws : List AV2} {B : Box} {s : Nat} (h : callOk2 P a rx ry ws B s = true) :
    ∃ k e, av2 ws 0 = .con k ∧ P.T[k.toNat]? = some e ∧ ws.length = P.n ∧
      ((P.any && e.free false) || coordOk (av2 ws e.px) B e.B.xl e.B.xh) = true ∧
      ((P.any && e.free true) || coordOk (av2 ws e.py) B e.B.yl e.B.yh) = true ∧
      fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xl B.yl = true ∧ fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xl B.yh = true ∧
      fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xh B.yl = true ∧ fits e (av2 ws e.px) (av2 ws e.py) a rx ry s B.xh B.yh = true := by
  unfold callOk2 at h
  split at h
  · rename_i k h0
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h
      exact ⟨k, e, h0, he, g1, g2, g3, g4, g5, g6, g7⟩
    · cases h
  · cases h

/-- The words of a call of the dispatcher are as `entry2` says, for the (x, y) of that call. -/
theorem entry2_holds {P : Par2} {e : Ent2} {p : W × W} {k l : W} {ws : List W} (hn : ws.length = P.n)
    (h0 : ∀ w, ws[0]? = some w → w = k) (hx : ∀ w, ws[e.px]? = some w → w = p.1)
    (hy : e.py ≠ e.px → ∀ w, ws[e.py]? = some w → w = p.2) (hl : l.toNat = P.idx) :
    List.Forall₂ (AV2.Holds p) (entry2 P k.toNat e) (ws ++ [l]) := by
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
        show _ = pick p false + 0
        rw [hx _ (List.getElem?_eq_getElem hi')]; exact (BitVec.add_zero _).symm
      · split
        · rename_i h1 h2; subst h2
          show _ = pick p true + 0
          rw [hy h1 _ (List.getElem?_eq_getElem hi')]; exact (BitVec.add_zero _).symm
        · trivial
  · show l = BitVec.ofNat 64 P.idx
    rw [← hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Runs -/

section
variable {tbl : Table}

/-- **chk2_sound.** An accepted code's runs cost what the claim allows, if every label's code is accepted. -/
theorem chk2_sound {P : Par2} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : ∀ (k : Nat) (e : Ent2), P.T[k]? = some e → chk2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 = true) :
    ∀ (N : Nat) {c : WCode} {ρA : List AV2} {ρ : List W} {p : W × W} {B : Box} {s a rx ry : Nat} {m : WMem} {W₁ : WSt × WMem},
      chk2 P a rx ry c ρA B s = true → List.Forall₂ (AV2.Holds p) ρA ρ → B.In p → WN tbl N (.run c ρ [], m) W₁ →
      ∃ t, s + t ≤ a + rx * p.1.toNat + ry * p.2.toNat ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c ρA ρ p B s a rx ry m W₁ hc hρ hB hr
  have hcost := chk2_cost hc hB
  have hn := Box.not_empty hB
  have hlow := low_le (a := a) (rx := rx) (ry := ry) hB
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
      cases c₁ <;> simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hc
      rename_i o
      simp only [stepW, Option.some.injEq] at hs; subst hs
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
          have := ih n (by omega) hc.2 (List.rel_append (evalA2_sound hρ o he) hρ) hB hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
    | load off i c =>
      simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first
        | exact glue hnt hs0 (ended rfl hr hcost)
        | exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial hρ) hB hr)
    | store off i v c =>
      simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first
        | exact glue hnt hs0 (ended rfl hr hcost)
        | exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial (.cons trivial hρ)) hB hr)
    | mop q os c =>
      simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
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
            exact glue hnt hs0 (ih n (by omega) hc.2 (.cons (mopA2_sound (evalA2_sound hρ _ he) hd ha hB) hρ) hB hr)
    | case _ _ _ _ _ => simp [chk2] at hc
    | ite o c₁ c₂ =>
      simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_head2 (evalA2_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) hc.1.2 hρ (refine2_sound (t := true) hw hB) hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 hρ (refine2_sound (t := false) hw hB) hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y =>
      simp only [chk2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hl⟩, hcall⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i l ws hf hy
        have hlv := holds_head2 (evalA2_sound hρ f hf)
        have hidx : l.toNat = P.idx := by
          split at hl
          · rename_i l' hl'
            rw [hl'] at hlv
            rw [show l = l' from hlv]; exact of_decide_eq_true hl
          · cases hl
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        have hws := evalA2_sound hρ y hy
        obtain ⟨k, e, g0, ge, gn, gx, gy, c1, c2, c3, c4⟩ := callOk2_spec hcall
        obtain ⟨x', hx1, hx2, hx3, hx4⟩ := coord_val (j := false) (pos := e.px) gx hB (fun w hw => holds_av2 hws e.px hw)
        obtain ⟨y', hy1, hy2, hy3, hy4⟩ := coord_val (j := true) (pos := e.py) gy hB (fun w hw => holds_av2 hws e.py hw)
        have hent : List.Forall₂ (AV2.Holds (x', y')) (entry2 P k.toNat e) (ws ++ [l]) :=
          entry2_holds (by rw [← hws.length_eq]; exact gn)
            (fun w hw => by have := holds_av2 hws 0 hw; rw [g0] at this; exact this)
            hx1 (fun _ => hy1) hidx
        have hB2 : e.B.In (x', y') := ⟨hx2, hx3, hy2, hy3⟩
        obtain ⟨t, t1, t2⟩ := ih n (by omega) (hT _ e ge) hent hB2 hr
        have hB3 := hB
        obtain ⟨b1, b2, b3, b4⟩ := hB3
        have hin := fits_inside gx gy c1 c2 c3 c4 b1 b2 b3 b4
        simp only [Ent2.rate] at hx4 hy4
        dsimp only at t1
        exact ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs

theorem labels2_spec {P : Par2} {body : WCode} : ∀ {es : List Ent2} {k : Nat}, labels2 P body es k = true → ∀ (i : Nat) (e : Ent2),
    es[i]? = some e → chk2 P e.a e.rx e.ry body (entry2 P (k + i) e) e.B 0 = true
  | [], _, _, i, e, he => by simp at he
  | e₀ :: es, k, h, i, e, he => by
    simp only [labels2, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; exact h.1
    | succ i =>
      have := labels2_spec h.2 i e (by simpa using he)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

/-- **cheap_label2.** If the checker accepts every label, then from label k, with (x, y) in its box, every run costs at most
    a + rx * x + ry * y. -/
theorem cheap_label2 {P : Par2} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labels2 P body P.T 0 = true) {k : Nat} {e : Ent2} (he : P.T[k]? = some e) {p : W × W} {ρ : List W}
    (hρ : List.Forall₂ (AV2.Holds p) (entry2 P k e) ρ) (hB : e.B.In p) (m : WMem) :
    Cheap tbl (e.a + e.rx * p.1.toNat + e.ry * p.2.toNat) (.run body ρ [], m) := by
  have hT' : ∀ (k : Nat) (e : Ent2), P.T[k]? = some e → chk2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 = true :=
    fun k e he => by have := labels2_spec hT k e he; rwa [Nat.zero_add] at this
  intro N W₁ hr
  obtain ⟨t, t1, t2⟩ := chk2_sound hnt hbody hT' N (hT' k e he) hρ hB hr
  exact ⟨t, by omega, t2⟩

/-! ## The code before the first call -/

/-- Follow the main code to its call of the dispatcher: the price, the callee's word, the argument's words. No test is allowed on the way. -/
def lead2 (P : Par2) : WCode → List AV2 → Nat → Option (Nat × List AV2 × List AV2)
  | .letE c₁ c₂, ρ, s =>
    match c₁ with
    | .ret o => lead2 P c₂ (evalA2 ρ o ++ ρ) (s + (7 + cost P.nt (.ret o)))
    | _ => none
  | .load off i c, ρ, s => lead2 P c (.top :: ρ) (s + cost P.nt (.load off i c))
  | .mop q os c, ρ, s => lead2 P c (mopA2 P.w32 full q (evalA2 ρ (catOf os)) :: ρ) (s + cost P.nt (.mop q os c))
  | .app f x, ρ, s => some (s + cost P.nt (.app f x), evalA2 ρ f, evalA2 ρ x)
  | _, _, _ => none

/-- The price of the main code, its first label, and the first (x, y). Nothing is known of the n₀ words it starts with. -/
def start2 (P : Par2) (main : WCode) (n₀ : Nat) : Option (Nat × Nat × W × W) :=
  match lead2 P main (List.replicate n₀ .top) 0 with
  | some (s, f, ws) =>
    match av2 f 0, av2 ws 0 with
    | .con l, .con k =>
      match P.T[k.toNat]? with
      | some e =>
        match av2 ws e.px, av2 ws e.py with
        | .con w1, .con w2 => if l.toNat = P.idx ∧ ws.length = P.n then some (s, k.toNat, w1, w2) else none
        | _, _ => none
      | none => none
    | _, _ => none
  | none => none

theorem lead2_mono {P : Par2} {fA wsA : List AV2} {s' : Nat} : ∀ (c : WCode) {ρA : List AV2} {s : Nat},
    lead2 P c ρA s = some (s', fA, wsA) → s + cost P.nt c ≤ s'
  | .letE c₁ c₂, ρA, s, h => by
    cases c₁ <;> simp only [lead2, reduceCtorEq] at h
    have := lead2_mono c₂ h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | .load off i c, ρA, s, h => by simp only [lead2] at h; have := lead2_mono c h; omega
  | .mop q os c, ρA, s, h => by simp only [lead2] at h; have := lead2_mono c h; omega
  | .app f x, ρA, s, h => by simp only [lead2, Option.some.injEq, Prod.mk.injEq] at h; omega
  | .ret _, _, _, h => by simp [lead2] at h
  | .store _ _ _ _, _, _, h => by simp [lead2] at h
  | .ite _ _ _, _, _, h => by simp [lead2] at h
  | .case _ _ _ _ _, _, _, h => by simp [lead2] at h

theorem lead2_sound {P : Par2} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body)) {p : W × W}
    {B s' : Nat} {fA wsA : List AV2} (hf : ∀ l, List.Forall₂ (AV2.Holds p) fA [l] → l.toNat = P.idx)
    (hB : ∀ ws l m, l.toNat = P.idx → List.Forall₂ (AV2.Holds p) wsA ws → Cheap tbl B (.run body (ws ++ [l]) [], m)) :
    ∀ (c : WCode) {ρA : List AV2} {ρ : List W} {s n : Nat} {m : WMem} {W₁ : WSt × WMem}, lead2 P c ρA s = some (s', fA, wsA) →
      List.Forall₂ (AV2.Holds p) ρA ρ → WN tbl n (.run c ρ [], m) W₁ → ∃ t, s + t ≤ s' + B ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro c
  induction c with
  | ret _ => intro _ _ _ _ _ _ h; simp [lead2] at h
  | store _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [lead2] at h
  | ite _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [lead2] at h
  | case _ _ _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [lead2] at h
  | letE c₁ c₂ _ ih =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := lead2_mono _ h
    cases c₁ <;> simp only [lead2, reduceCtorEq] at h
    rename_i o _
    have hc2 := lead2_mono _ h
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
          have := ih h (List.rel_append (evalA2_sound hρ o he) hρ) hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
  | load off i c ih =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := lead2_mono _ h
    simp only [lead2] at h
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
    have hcost := lead2_mono _ h
    simp only [lead2] at h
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
            exact glue hnt hs0 (ih h (.cons (mopA2_sound (evalA2_sound hρ _ he) hd ha (full_in p)) hρ) hr)
  | app f y =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := lead2_mono _ h
    simp only [lead2, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr with
    | refl => exact ⟨0, by omega, .refl _⟩
    | step hs hr =>
      have hs0 := hs
      simp only [stepW] at hs
      split at hs
      · rename_i l ws he hy
        have hidx := hf l (evalA2_sound hρ f he)
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        obtain ⟨t, t1, t2⟩ := hB ws l m hidx (evalA2_sound hρ y hy) _ _ hr
        exact glue hnt hs0 ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · cases hs

/-- **cheap_main2.** The bound for a whole program: the main code's price, and the claim of its first label at its first (x, y). -/
theorem cheap_main2 {P : Par2} (hnt : tbl.length = P.nt) {body main : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labels2 P body P.T 0 = true) {n₀ s k : Nat} {w1 w2 : W} (hstart : start2 P main n₀ = some (s, k, w1, w2)) {e : Ent2}
    (he : P.T[k]? = some e) (hB : e.B.In (w1, w2)) {ρ₀ : List W} (hn : ρ₀.length = n₀) (m : WMem) :
    Cheap tbl (s + (e.a + e.rx * w1.toNat + e.ry * w2.toNat)) (.run main ρ₀ [], m) := by
  unfold start2 at hstart
  split at hstart
  · rename_i s' fA wsA hl
    split at hstart
    · rename_i l k' hf h0
      split at hstart
      · rename_i e' he'
        split at hstart
        · rename_i w1' w2' hp1 hp2
          split at hstart
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hstart
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hstart
            have hee : e = e' := by rw [he] at he'; exact Option.some.inj he'
            subst hee
            intro N W₁ hr
            have hρ : List.Forall₂ (AV2.Holds (w1', w2')) (List.replicate n₀ .top) ρ₀ := by
              subst hn
              clear hl hr
              induction ρ₀ with
              | nil => exact .nil
              | cons _ _ ih => exact .cons trivial ih
            obtain ⟨t, t1, t2⟩ := lead2_sound hnt hbody (p := (w1', w2')) (B := e.a + e.rx * w1'.toNat + e.ry * w2'.toNat)
              (fun l₁ h => by have := holds_av2 h 0 rfl; rw [hf] at this; rw [show l₁ = l from this]; exact hcond.1)
              (fun ws l₁ m hidx hws => cheap_label2 hnt hbody hT he
                (entry2_holds (by rw [← hws.length_eq]; exact hcond.2)
                  (fun w hw => by have := holds_av2 hws 0 hw; rw [h0] at this; exact this)
                  (fun w hw => by have := holds_av2 hws e.px hw; rw [hp1] at this; exact this)
                  (fun _ w hw => by have := holds_av2 hws e.py hw; rw [hp2] at this; exact this) hidx) hB m)
              main hl hρ hr
            exact ⟨t, by omega, t2⟩
          · cases hstart
        · cases hstart
      · cases hstart
    · cases hstart
  · cases hstart

end

end Brownfield.NS2

#print axioms Brownfield.NS2.chk2_sound
#print axioms Brownfield.NS2.cheap_main2
