/-
  STATUS-vir row 1010, PRICE-STEPS-DN arm C, STEP 1 (a baseline, built before any rule changes): StepsCheckL.lean and
  StepsCheckK.lean merged into one standalone copy under new names (mk_g0.py: L's text, with K's `negIdx`, `chkLet`, `chkG`
  (let-blocks, FAULT leaves, D-STORE) and their proofs in place of `chkG` and `chkG_sound`; every name by a fixed map, L to G).
  Nothing proved elsewhere is edited. Step 2 replaces x by g (PRICE-STEPS-DN ADDENDUM 1); until then this file says what
  StepsCheckK says.
-/
import Brownfield.StepsCheck2

namespace Brownfield.NSG
open VIRC S3 K7 Brownfield.NS Brownfield.NS2

/-! ## What is known of a word -/

/-- The tracked words: x, the index, the length. -/
structure LPG where
  x : W
  i : W
  l : W

/-- d: the cells left from the index to the length. -/
def LPG.d (p : LPG) : Nat := (p.l.toInt - p.i.toInt).toNat

theorem LPG.d_le (p : LPG) : p.d ≤ 2 ^ 64 := by
  have h1 : p.l.toInt < 2 ^ 63 := BitVec.toInt_lt
  have h2 : -2 ^ 63 ≤ p.i.toInt := BitVec.le_toInt p.i
  unfold LPG.d
  omega

/-- With the index 0, d is the length's toNat (as an Int). -/
theorem LPG.d_zero (x l : W) : (LPG.mk x 0 l).d = l.toInt.toNat := by
  simp [LPG.d]

/-- (x, d) is in the box. -/
abbrev InG (B : Box) (p : LPG) : Prop := B.xl ≤ p.x.toNat ∧ p.x.toNat ≤ B.xh ∧ B.yl ≤ p.d ∧ p.d ≤ B.yh

/-- `top`: nothing. `con c`: it is c. `lin c`: it is x + c. `rng n a b`: the truth value of "a ≤ x ≤ b", negated if n.
    `idx c`: its toInt is the index's plus c. `len`: it is the length word. -/
inductive AVG
  | top
  | con (c : W)
  | lin (c : W)
  | rng (n : Bool) (a b : Nat)
  | idx (c : Int)
  | len

def AVG.Holds (p : LPG) : AVG → W → Prop
  | .top, _ => True
  | .con c, w => w = c
  | .lin c, w => w = p.x + c
  | .rng n a b, w => w = boolW (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b))
  | .idx c, w => w.toInt = p.i.toInt + c
  | .len, w => w = p.l

def avG (l : List AVG) (i : Nat) : AVG := l.getD i .top

def notG : AVG → AVG
  | .con c => .con (1 - c)
  | .rng n a b => .rng (!n) a b
  | _ => .top

/-- D-IDX: a checked add or subtraction of a constant to the index. -/
def arithG : AOp → AVG → AVG → AVG
  | .eq, .con a, .con b => .con (boolW (decide (a = b)))
  | .add, .idx c, .con d => .idx (c + d.toInt)
  | .add, .con d, .idx c => .idx (c + d.toInt)
  | .sub, .idx c, .con d => .idx (c - d.toInt)
  | _, _, _ => .top

def evalAG (ρ : List AVG) : WOpd → List AVG
  | .slice off len => (ρ.drop off).take len
  | .imm ws => ws.map .con
  | .arith op a b => [arithG op (avG (evalAG ρ a) 0) (avG (evalAG ρ b) 0)]
  | .bnot a => [notG (avG (evalAG ρ a) 0)]
  | .cat a b => evalAG ρ a ++ evalAG ρ b
  | .take n a => (evalAG ρ a).take n
  | .drop n a => (evalAG ρ a).drop n
  | .tag t pad a => .con t :: evalAG ρ a ++ List.replicate pad (.con 0)

/-- X-MOP and X-TEST: a 64-bit add or subtraction of a constant to x; ule and ult of x itself; an equality of x + c with a
    constant (any c if `xoff`, else c = 0). Everything else is unknown. -/
def mopG (xoff : Bool) : VIRL2.MOp → List AVG → AVG
  | .bin .add .w64, [.lin c, .con d] => .lin (c + d)
  | .bin .sub .w64, [.lin c, .con d] => .lin (c - d)
  | .ofInt .w64, [.con c] => .con c
  | .cmp .ule .w64, [.con a, .lin c] => if c = 0 then .rng false a.toNat (2 ^ 64) else .top
  | .cmp .ule .w64, [.lin c, .con a] => if c = 0 then .rng false 0 a.toNat else .top
  | .cmp .ult .w64, [.con a, .lin c] => if c = 0 then .rng false (a.toNat + 1) (2 ^ 64) else .top
  | .cmp .ult .w64, [.lin c, .con a] => if c = 0 then .rng true a.toNat (2 ^ 64) else .top
  | .cmp .eq .w64, [.lin c, .con a] => if xoff = true ∨ c = 0 then .rng false (a - c).toNat (a - c).toNat else .top
  | .cmp .eq .w64, [.con a, .lin c] => if xoff = true ∨ c = 0 then .rng false (a - c).toNat (a - c).toNat else .top
  | _, _ => .top

/-- The box where a test came out as t. -/
def refineG (t : Bool) (v : AVG) (B : Box) : Box :=
  match v with
  | .con c => if c = boolW t then B else B.set false 1 0
  | .rng n a b =>
    if (t ^^ n) = true then B.set false (max B.xl a) (min B.xh b)
    else if a ≤ B.xl then B.set false (max B.xl (b + 1)) B.xh
    else if B.xh ≤ b then B.set false B.xl (min B.xh (a - 1))
    else B
  | _ => B

/-- The index's offset: `idx c`; or (D-ZERO) a constant k, when the claim's index is 0. -/
def ioff (zi : Bool) : AVG → Option Int
  | .idx c => some c
  | .con k => if zi = true then some k.toInt else none
  | _ => none

/-- D-LOAD: where a load at idx + c (c ≥ 0) of the capability whose length word is the claim's did not fault, d ≥ c + 1. -/
def ldRef (dl zi : Bool) (vl vi : AVG) (B : Box) : Box :=
  match dl, vl, ioff zi vi with
  | true, .len, some c => if 0 ≤ c then B.set true (max B.yl (c.toNat + 1)) B.yh else B
  | _, _, _ => B

/-! ## The checker -/

/-- A label's claim: x is the argument's word px; d is its word pl's toInt less its word pi's (or less 0 if zi); with (x, d) in
    the box B, every run costs at most a + rx * x + rd * d. -/
structure EntG where
  px : Nat
  pi : Nat
  pl : Nat
  zi : Bool
  a : Nat
  rx : Nat
  rd : Nat
  B : Box

/-- What does not change during a check: StepsCheck's four, and two arms that can be turned off (the controls). -/
structure ParG where
  nt : Nat
  idx : Nat
  n : Nat
  T : List EntG
  xoff : Bool
  dload : Bool

/-- A callee's x at the caller's x: the caller's x less (0 - c), or a constant. -/
def xval : AVG → Nat → Nat
  | .lin c, X => X - (0 - c).toNat
  | .con w, _ => w.toNat
  | _, _ => 0

/-- X-CALL: on the caller's box, v lands in [l, h]. -/
def xOk (v : AVG) (B : Box) (l h : Nat) : Bool :=
  match v with
  | .lin c => decide ((0 - c).toNat ≤ B.xl) && decide (l + (0 - c).toNat ≤ B.xl) && decide (B.xh ≤ h + (0 - c).toNat)
  | .con w => decide (l ≤ w.toNat) && decide (w.toNat ≤ h)
  | _ => false

/-- D-CALL: the callee's index is the caller's plus c (0 ≤ c ≤ d's low end), its length word is the caller's, and its d, the
    caller's less c, lands in [l, h]. -/
def dOk (zi : Bool) (vi vl : AVG) (B : Box) (l h : Nat) : Bool :=
  match ioff zi vi, vl with
  | some c, .len => decide (0 ≤ c) && decide (c.toNat ≤ B.yl) && decide (l + c.toNat ≤ B.yl) && decide (B.yh ≤ h + c.toNat)
  | _, _ => false

/-- How much d goes down in a call. -/
def dcut (zi : Bool) (vi : AVG) : Nat := ((ioff zi vi).getD 0).toNat

/-- At the caller's corner (X, D), the callee's claim and the price so far fit in the caller's claim. -/
def fitsG (e : EntG) (vx : AVG) (dc a rx rd s X D : Nat) : Bool :=
  decide (s + e.a + e.rx * xval vx X + e.rd * (D - dc) ≤ a + rx * X + rd * D)

/-- The dispatcher is called with label k, at the price s so far: k's claim has an index word, its x and d land in its box, and it
    fits at the four corners. -/
def callOkG (P : ParG) (a rx rd : Nat) (zi : Bool) (ws : List AVG) (B : Box) (s : Nat) : Bool :=
  match avG ws 0 with
  | .con k =>
    match P.T[k.toNat]? with
    | some e =>
      decide (ws.length = P.n) && !e.zi && xOk (avG ws e.px) B e.B.xl e.B.xh &&
        dOk zi (avG ws e.pi) (avG ws e.pl) B e.B.yl e.B.yh &&
        fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yl &&
        fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yh &&
        fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yl &&
        fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yh
    | none => false
  | _ => false

/-- A negative constant: a load at it faults. -/
def negIdx : AVG → Bool
  | .con c => decide (c.toInt < 0)
  | _ => false

theorem negIdx_sound {p : LPG} {v : AVG} {w : W} (h : negIdx v = true) (hv : v.Holds p w) : w.toInt < 0 := by
  cases v <;> simp only [negIdx, Bool.false_eq_true, decide_eq_true_eq] at h
  simp only [AVG.Holds] at hv
  rw [hv]; exact h

/-- A let-block's first part, its `ret` handing (the words, the box, the price) to `kont`. -/
def chkLet (P : ParG) (a rx rd : Nat) (zi : Bool) (kont : List AVG → Box → Nat → Bool) (c : WCode) (ρ : List AVG) (B : Box)
    (s : Nat) : Bool :=
  match c with
  | .ret o => B.empty || (decide (s + cost P.nt (.ret o) ≤ low a rx rd B) && kont (evalAG ρ o) B (s + cost P.nt (.ret o)))
  | .letE c₁ c₂ => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx rd B) &&
        chkLet P a rx rd zi kont c₂ (evalAG ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => false
  | .load off i c => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx rd B) &&
      (negIdx (avG (evalAG ρ i) 0) ||
        chkLet P a rx rd zi kont c (.top :: ρ) (ldRef P.dload zi (avG ρ (off + 1)) (avG (evalAG ρ i) 0) B)
          (s + cost P.nt (.load off i c))))
  | .store off i v c => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx rd B) &&
      chkLet P a rx rd zi kont c (.top :: .top :: ρ) (ldRef P.dload zi (avG ρ (off + 1)) (avG (evalAG ρ i) 0) B)
        (s + cost P.nt (.store off i v c)))
  | .app _ _ => B.empty
  | .ite o c₁ c₂ => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx rd B) &&
      chkLet P a rx rd zi kont c₁ ρ (refineG true (avG (evalAG ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkLet P a rx rd zi kont c₂ ρ (refineG false (avG (evalAG ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _ => false
  | .mop q os c => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx rd B) &&
      chkLet P a rx rd zi kont c (mopG P.xoff q (evalAG ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))
termination_by structural c

/-- `chkG`, with let-blocks. -/
def chkG (P : ParG) (a rx rd : Nat) (zi : Bool) (c : WCode) (ρ : List AVG) (B : Box) (s : Nat) : Bool :=
  match c with
  | .ret o => B.empty || decide (s + cost P.nt (.ret o) ≤ low a rx rd B)
  | .letE c₁ c₂ => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx rd B) &&
        chkG P a rx rd zi c₂ (evalAG ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => decide (s + 7 ≤ low a rx rd B) &&
        chkLet P a rx rd zi (fun ws B' s' => chkG P a rx rd zi c₂ (ws ++ ρ) B' s') c₁ ρ B (s + 7)
  | .load off i c => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx rd B) &&
      chkG P a rx rd zi c (.top :: ρ) (ldRef P.dload zi (avG ρ (off + 1)) (avG (evalAG ρ i) 0) B) (s + cost P.nt (.load off i c)))
  | .store off i v c => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx rd B) &&
      chkG P a rx rd zi c (.top :: .top :: ρ) (ldRef P.dload zi (avG ρ (off + 1)) (avG (evalAG ρ i) 0) B)
        (s + cost P.nt (.store off i v c)))
  | .app f x => B.empty ||
    (decide (s + cost P.nt (.app f x) ≤ low a rx rd B) &&
      (match avG (evalAG ρ f) 0 with
        | .con l => decide (l.toNat = P.idx)
        | _ => false) && callOkG P a rx rd zi (evalAG ρ x) B (s + cost P.nt (.app f x)))
  | .ite o c₁ c₂ => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx rd B) &&
      chkG P a rx rd zi c₁ ρ (refineG true (avG (evalAG ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkG P a rx rd zi c₂ ρ (refineG false (avG (evalAG ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _ => false
  | .mop q os c => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx rd B) &&
      chkG P a rx rd zi c (mopG P.xoff q (evalAG ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))
termination_by structural c

/-- The dispatcher's words at label k: the label, x, the index (unless zi) and the length at their places, nothing known of the
    others; then its own index. -/
def entryG (P : ParG) (k : Nat) (e : EntG) : List AVG :=
  (List.range P.n).map (fun i => if i = 0 then .con (BitVec.ofNat 64 k) else if i = e.px then .lin 0
    else if e.zi = false ∧ i = e.pi then .idx 0 else if i = e.pl then .len else .top) ++ [.con (BitVec.ofNat 64 P.idx)]

/-- The checker accepts every label from k on. -/
def labelsG (P : ParG) (body : WCode) : List EntG → Nat → Bool
  | [], _ => true
  | e :: es, k => chkG P e.a e.rx e.rd e.zi body (entryG P k e) e.B 0 && labelsG P body es (k + 1)

/-- The labels from k on that the checker does not accept: the controls name them. -/
def refusedG (P : ParG) (body : WCode) : List EntG → Nat → List Nat
  | [], _ => []
  | e :: es, k => (if chkG P e.a e.rx e.rd e.zi body (entryG P k e) e.B 0 then [] else [k]) ++ refusedG P body es (k + 1)

/-! ## It is right -/

theorem holds_avG {p : LPG} {l : List AVG} {ws : List W} (h : List.Forall₂ (AVG.Holds p) l ws) (i : Nat) {w : W}
    (hw : ws[i]? = some w) : (avG l i).Holds p w := by
  induction h generalizing i with
  | nil => simp at hw
  | cons h1 _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw; exact h1
    | succ i => exact ih i (by simpa using hw)

theorem holds_headG {p : LPG} {l : List AVG} {w : W} (h : List.Forall₂ (AVG.Holds p) l [w]) : (avG l 0).Holds p w :=
  holds_avG h 0 rfl

/-- A known abstract word has a word under it. -/
theorem holds_getD {p : LPG} {l : List AVG} {ws : List W} (h : List.Forall₂ (AVG.Holds p) l ws) (i : Nat)
    (hnt : avG l i ≠ .top) : (avG l i).Holds p (ws[i]?.getD 0) := by
  cases hw : ws[i]? with
  | some w => exact holds_avG h i hw
  | none =>
    have hlen := h.length_eq
    have hn : l[i]? = none := by rw [List.getElem?_eq_none_iff] at hw ⊢; omega
    exact absurd (by simp [avG, List.getD_eq_getElem?_getD, hn]) hnt

theorem notG_sound {p : LPG} {w : W} {v : AVG} (h : v.Holds p w) : (notG v).Holds p (1 - w) := by
  cases v with
  | con c => obtain rfl : w = c := h; rfl
  | rng n a b =>
    have h' : w = boolW (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b)) := h
    subst h'
    show _ = boolW (!n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b))
    cases n <;> cases decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b) <;> rfl
  | _ => trivial

/-- A checked result that is a word: the word, and its toInt is the sum. -/
theorem chk_ok {n : Int} {ws : List W} (h : VIRC.chk n = .ok ws) : ws = [BitVec.ofInt 64 n] ∧ (BitVec.ofInt 64 n).toInt = n := by
  unfold VIRC.chk at h
  split at h
  · rename_i hr
    simp only [WRes.ok.injEq] at h
    refine ⟨h.symm, ?_⟩
    simp only [inRange, decide_eq_true_eq] at hr
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  · cases h

theorem arithG_sound {p : LPG} {a b : W} {op : AOp} {u v : AVG} {ws : List W} (hu : u.Holds p a) (hv : v.Holds p b)
    (h : op.apply a b = .ok ws) : ∃ w, ws = [w] ∧ (arithG op u v).Holds p w := by
  have h1 : ∃ w, ws = [w] := by
    cases op <;> simp only [AOp.apply, VIRC.chk] at h <;> (try split at h) <;> simp only [WRes.ok.injEq, reduceCtorEq] at h <;> exact ⟨_, h.symm⟩
  obtain ⟨w, rfl⟩ := h1
  refine ⟨w, rfl, ?_⟩
  unfold arithG
  split
  · obtain rfl : a = _ := hu
    obtain rfl : b = _ := hv
    simp only [AOp.apply, WRes.ok.injEq, List.cons.injEq, and_true] at h
    exact h.symm
  · rename_i c d
    have ha : a.toInt = p.i.toInt + c := hu
    obtain rfl : b = d := hv
    obtain ⟨h1, h2⟩ := chk_ok (show VIRC.chk (a.toInt + b.toInt) = .ok [w] from h)
    simp only [List.cons.injEq, and_true] at h1
    show w.toInt = p.i.toInt + (c + b.toInt)
    rw [h1, h2, ha, Int.add_assoc]
  · rename_i d c
    obtain rfl : a = d := hu
    have hb : b.toInt = p.i.toInt + c := hv
    obtain ⟨h1, h2⟩ := chk_ok (show VIRC.chk (a.toInt + b.toInt) = .ok [w] from h)
    simp only [List.cons.injEq, and_true] at h1
    show w.toInt = p.i.toInt + (c + a.toInt)
    rw [h1, h2, hb]; omega
  · rename_i c d
    have ha : a.toInt = p.i.toInt + c := hu
    obtain rfl : b = d := hv
    obtain ⟨h1, h2⟩ := chk_ok (show VIRC.chk (a.toInt - b.toInt) = .ok [w] from h)
    simp only [List.cons.injEq, and_true] at h1
    show w.toInt = p.i.toInt + (c - b.toInt)
    rw [h1, h2, ha]; omega
  · trivial

/-- **evalAG_sound.** Where an operand has a value, its words are as the abstract ones say. -/
theorem evalAG_sound {p : LPG} {ρA : List AVG} {ρ : List W} (h : List.Forall₂ (AVG.Holds p) ρA ρ) :
    ∀ (o : WOpd) {ws : List W}, evalW ρ o = .ok ws → List.Forall₂ (AVG.Holds p) (evalAG ρA o) ws
  | .slice off len, ws, he => by
    simp only [evalW] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact List.forall₂_take _ (List.forall₂_drop _ h)
    · cases he
  | .imm us, ws, he => by
    simp only [evalW, WRes.ok.injEq] at he; subst he
    simp only [evalAG]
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
      obtain ⟨w, rfl, hw⟩ := arithG_sound (holds_headG (evalAG_sound h a ha)) (holds_headG (evalAG_sound h b hb)) he
      exact .cons hw .nil
    · cases he
  | .bnot a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact .cons (notG_sound (holds_headG (evalAG_sound h a ha))) .nil
    · cases he
  | .cat a b, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    cases hb : evalW ρ b <;> simp only [hb, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.rel_append (evalAG_sound h a ha) (evalAG_sound h b hb)
  | .take n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_take _ (evalAG_sound h a ha)
  | .drop n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_drop _ (evalAG_sound h a ha)
  | .tag t pad a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    refine List.rel_append (R := AVG.Holds p) (.cons (show (AVG.con t).Holds p t from rfl) (evalAG_sound h a ha)) ?_
    induction pad with
    | zero => exact .nil
    | succ n ih => exact .cons rfl ih

theorem rng_holdsG {p : LPG} {n b : Bool} {a c : Nat} (h : b = (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ c))) :
    (AVG.rng n a c).Holds p (boolW b) :=
  congrArg boolW h

/-- x + c = z exactly where x is z - c. -/
theorem eq_off (x c z : W) : (x + c = z) ↔ ((z - c).toNat ≤ x.toNat ∧ x.toNat ≤ (z - c).toNat) := by
  constructor
  · rintro rfl
    rw [BitVec.add_sub_cancel]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro h
    have : x = z - c := BitVec.eq_of_toNat_eq (by omega)
    rw [this, BitVec.sub_add_cancel]

/-- **mopG_sound.** An operation's answer is as the abstract one says. -/
theorem mopG_sound {p : LPG} {xoff : Bool} {q : VIRL2.MOp} {vs : List AVG} {xs : List W} {cs : List VIRL2.Const}
    {r : VIRL2.Const} (h : List.Forall₂ (AVG.Holds p) vs xs) (hd : decWL q.args xs = some cs) (hr : q.apply cs = some r) :
    (mopG xoff q vs).Holds p (encW r) := by
  have two : ∀ {u v : AVG}, vs = [u, v] → q.args = [.bits .w64, .bits .w64] →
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
  have hc0 : ∀ {c y : W}, c = 0 → (AVG.lin c).Holds p y → y = p.x := by
    rintro c y rfl hy; exact (show y = p.x + 0 from hy).trans (BitVec.add_zero _)
  unfold mopG
  split
  · rename_i c d
    obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
    obtain rfl : y = p.x + c := h1
    obtain rfl : z = d := h2
    obtain rfl := Option.some.inj ((apply_bin .add .w64 _ _).symm.trans hr)
    show BitVec.setWidth 64 ((p.x + c : W) + (z : W)) = p.x + (c + z)
    rw [BitVec.setWidth_eq, BitVec.add_assoc]
  · rename_i c d
    obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
    obtain rfl : y = p.x + c := h1
    obtain rfl : z = d := h2
    obtain rfl := Option.some.inj ((apply_bin .sub .w64 _ _).symm.trans hr)
    show BitVec.setWidth 64 ((p.x + c : W) - (z : W)) = p.x + (c - z)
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
      obtain rfl := Option.some.inj ((apply_cmp .ule .w64 _ _).symm.trans hr)
      have hx := p.x.isLt
      refine rng_holdsG ?_
      show BitVec.ule (y : W) (p.x : W) = _
      rw [BitVec.ule_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .ule .w64 _ _).symm.trans hr)
      have hx := p.x.isLt
      refine rng_holdsG ?_
      show BitVec.ule (p.x : W) (z : W) = _
      rw [BitVec.ule_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i a c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl := hc0 hc h2
      obtain rfl := Option.some.inj ((apply_cmp .ult .w64 _ _).symm.trans hr)
      have hx := p.x.isLt
      refine rng_holdsG ?_
      show BitVec.ult (y : W) (p.x : W) = _
      rw [BitVec.ult_eq_decide, Bool.false_xor, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl := hc0 hc h1
      obtain rfl := Option.some.inj ((apply_cmp .ult .w64 _ _).symm.trans hr)
      have hx := p.x.isLt
      refine rng_holdsG ?_
      show BitVec.ult (p.x : W) (z : W) = _
      rw [BitVec.ult_eq_decide, Bool.true_xor, ← decide_not, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl : y = p.x + c := h1
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 _ _).symm.trans hr)
      refine rng_holdsG ?_
      show decide ((p.x + c : W) = (z : W)) = _
      rw [Bool.false_xor, decide_eq_decide]
      exact eq_off _ _ _
    · trivial
  · split
    · rename_i a c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl : z = p.x + c := h2
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 _ _).symm.trans hr)
      refine rng_holdsG ?_
      show decide ((y : W) = (p.x + c : W)) = _
      rw [Bool.false_xor, decide_eq_decide, eq_comm]
      exact eq_off _ _ _
    · trivial
  · trivial

theorem InG.setx {B : Box} {p : LPG} {l h : Nat} (hB : InG B p) (h1 : l ≤ p.x.toNat) (h2 : p.x.toNat ≤ h) :
    InG (B.set false l h) p :=
  ⟨h1, h2, hB.2.2.1, hB.2.2.2⟩

theorem InG.setd {B : Box} {p : LPG} {l h : Nat} (hB : InG B p) (h1 : l ≤ p.d) (h2 : p.d ≤ h) : InG (B.set true l h) p :=
  ⟨hB.1, hB.2.1, h1, h2⟩

theorem InG.not_empty {B : Box} {p : LPG} (h : InG B p) : B.empty = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 : ¬ B.xh < B.xl := by omega
  have a2 : ¬ B.yh < B.yl := by omega
  simp only [Box.empty, a1, a2, decide_false, Bool.or_false]

theorem low_leG {a rx rd : Nat} {B : Box} {p : LPG} (h : InG B p) : low a rx rd B ≤ a + rx * p.x.toNat + rd * p.d := by
  obtain ⟨h1, -, h3, -⟩ := h
  have := Nat.mul_le_mul_left rx h1
  have := Nat.mul_le_mul_left rd h3
  unfold low; omega

/-- Where a test came out as t, (x, d) is in the smaller box. -/
theorem refineG_sound {p : LPG} {t : Bool} {v : AVG} {B : Box} (h : v.Holds p (boolW t)) (hB : InG B p) :
    InG (refineG t v B) p := by
  cases v with
  | con c =>
    have hc : c = boolW t := (show boolW t = c from h).symm
    simp only [refineG, if_pos hc]; exact hB
  | rng n a b =>
    have hp : (t ^^ n) = decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b) := by
      have := boolW_inj (show boolW t = boolW (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b)) from h)
      rw [this]; cases n <;> simp
    have g1 := hB.1
    have g2 := hB.2.1
    simp only [refineG]
    split
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      exact hB.setx (by omega) (by omega)
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      split
      · exact hB.setx (by omega) (by omega)
      · split
        · exact hB.setx (by omega) (by omega)
        · exact hB
  | _ => exact hB

theorem ioff_sound {p : LPG} {zi : Bool} {v : AVG} {w : W} {c : Int} (h : ioff zi v = some c) (hv : v.Holds p w)
    (hz : zi = true → p.i = 0) : w.toInt = p.i.toInt + c := by
  cases v with
  | idx c' => simp only [ioff, Option.some.injEq] at h; subst h; exact hv
  | con k =>
    simp only [ioff] at h
    split at h
    · rename_i hzi
      simp only [Option.some.injEq] at h; subst h
      obtain rfl : w = k := hv
      rw [hz hzi]; simp
    · cases h
  | _ => simp [ioff] at h

/-- D-LOAD is right: a load that did not fault, at index idx + c (c ≥ 0) against the length word, leaves d ≥ c + 1. -/
theorem ldRef_sound {p : LPG} {dl zi : Bool} {vl vi : AVG} {B : Box} {lw iw : W}
    (hl : vl.Holds p lw) (hi : vi.Holds p iw) (hz : zi = true → p.i = 0)
    (hin : 0 ≤ iw.toInt ∧ iw.toInt < lw.toInt) (hB : InG B p) : InG (ldRef dl zi vl vi B) p := by
  unfold ldRef
  split
  · rename_i c hc
    obtain rfl : lw = p.l := hl
    have hi' := ioff_sound hc hi hz
    split
    · rename_i h0
      have g3 := hB.2.2.1
      have g4 := hB.2.2.2
      have : c.toNat + 1 ≤ p.d := by unfold LPG.d; omega
      exact hB.setd (by omega) g4
    · exact hB
  · exact hB

/-! ## The four corners decide -/

theorem dOk_ne {zi : Bool} {vi vl : AVG} {B : Box} {l h : Nat} (hok : dOk zi vi vl B l h = true) :
    vi ≠ .top ∧ vl ≠ .top := by
  unfold dOk at hok
  split at hok
  · rename_i c hc
    refine ⟨fun h => ?_, fun h => AVG.noConfusion h⟩
    subst h; simp [ioff] at hc
  · cases hok

/-- A callee's d: the caller's less c, in the callee's interval, and c is at most the box's low end. -/
theorem d_val {zi : Bool} {vi vl : AVG} {B : Box} {p : LPG} {l h : Nat} {x' i' l' : W}
    (hok : dOk zi vi vl B l h = true) (hB : InG B p) (hz : zi = true → p.i = 0)
    (hi : vi.Holds p i') (hl : vl.Holds p l') :
    l ≤ (LPG.mk x' i' l').d ∧ (LPG.mk x' i' l').d ≤ h ∧ (LPG.mk x' i' l').d = p.d - dcut zi vi ∧ dcut zi vi ≤ B.yl := by
  unfold dOk at hok
  split at hok
  · rename_i c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
    obtain rfl : l' = p.l := hl
    have hi' := ioff_sound hc hi hz
    have g3 := hB.2.2.1
    have g4 := hB.2.2.2
    simp only [dcut, hc, Option.getD_some, LPG.d] at g3 g4 ⊢
    omega
  · cases hok

/-- A callee's x: the word in the call at its place (if any) is x', x' is in the callee's interval, and its price is xval's. -/
theorem x_val {e : EntG} {v : AVG} {B : Box} {p : LPG} {ws : List W} {pos : Nat}
    (hok : xOk v B e.B.xl e.B.xh = true) (hB : InG B p) (hv : ∀ w, ws[pos]? = some w → v.Holds p w) :
    ∃ x' : W, (∀ w, ws[pos]? = some w → w = x') ∧ e.B.xl ≤ x'.toNat ∧ x'.toNat ≤ e.B.xh ∧ x'.toNat = xval v p.x.toNat := by
  cases v with
  | lin c =>
    simp only [xOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hd, h1⟩, h2⟩ := hok
    have g1 := hB.1
    have g2 := hB.2.1
    have hx' : (p.x + c).toNat = p.x.toNat - (0 - c).toNat := by
      have : (0 - c).toNat ≤ p.x.toNat := by omega
      revert this; bv_omega
    exact ⟨p.x + c, fun w hw => hv w hw, by omega, by omega, by rw [hx', xval]⟩
  | con w0 =>
    simp only [xOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨w0, fun w hw => hv w hw, hok.1, hok.2, rfl⟩
  | _ => simp [xOk] at hok

theorem fits_insideG {e : EntG} {vx : AVG} {dc a rx rd s : Nat} {B : Box}
    (hx : xOk vx B e.B.xl e.B.xh = true) (hdc : dc ≤ B.yl)
    (c1 : fitsG e vx dc a rx rd s B.xl B.yl = true) (c2 : fitsG e vx dc a rx rd s B.xl B.yh = true)
    (c3 : fitsG e vx dc a rx rd s B.xh B.yl = true) (c4 : fitsG e vx dc a rx rd s B.xh B.yh = true)
    {X D : Nat} (hX1 : B.xl ≤ X) (hX2 : X ≤ B.xh) (hD1 : B.yl ≤ D) (hD2 : D ≤ B.yh) :
    s + e.a + e.rx * xval vx X + e.rd * (D - dc) ≤ a + rx * X + rd * D := by
  have tx : ∃ κ μ δ : Nat, ∀ X, B.xl ≤ X → e.rx * xval vx X + δ = κ + μ * X := by
    cases vx with
    | lin c =>
      simp only [xOk, Bool.and_eq_true, decide_eq_true_eq] at hx
      refine ⟨0, e.rx, e.rx * (0 - c).toNat, fun X hX => ?_⟩
      have : (0 - c).toNat ≤ X := by omega
      simp only [xval]
      rw [← Nat.mul_add, Nat.sub_add_cancel this]; omega
    | con w => exact ⟨e.rx * w.toNat, 0, 0, fun X _ => by simp [xval]⟩
    | _ => simp [xOk] at hx
  obtain ⟨κ, μ, δ, f1⟩ := tx
  have td : ∀ D, B.yl ≤ D → e.rd * (D - dc) + e.rd * dc = e.rd * D := by
    intro D hD; rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  simp only [fitsG, decide_eq_true_eq] at c1 c2 c3 c4
  have k1 := f1 B.xl (Nat.le_refl _)
  have k3 := f1 B.xh (by omega)
  have k0 := f1 X hX1
  have d1 := td B.yl (Nat.le_refl _)
  have d2 := td B.yh (by omega)
  have d0 := td D hD1
  have := nbox (g := s + e.a + κ) (u := μ) (v := e.rd) (f := a + δ + e.rd * dc) (r := rx) (q := rd)
    (by omega) (by omega) (by omega) (by omega) hX1 hX2 hD1 hD2
  omega

theorem chkLet_cost {P : ParG} {a rx rd : Nat} {zi : Bool} {kont : List AVG → Box → Nat → Bool} {c : WCode} {ρA : List AVG}
    {B : Box} {s : Nat} {p : LPG} (h : chkLet P a rx rd zi kont c ρA B s = true) (hB : InG B p) :
    s + cost P.nt c ≤ a + rx * p.x.toNat + rd * p.d := by
  have hx := low_leG (a := a) (rx := rx) (rd := rd) hB
  have hn := InG.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkLet] at h
  | app _ _ => simp [chkLet, hn] at h
  | letE c₁ c₂ =>
    cases c₁ <;> simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | _ =>
    simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem chkG_cost {P : ParG} {a rx rd : Nat} {zi : Bool} {c : WCode} {ρA : List AVG} {B : Box} {s : Nat} {p : LPG}
    (h : chkG P a rx rd zi c ρA B s = true) (hB : InG B p) : s + cost P.nt c ≤ a + rx * p.x.toNat + rd * p.d := by
  have hx := low_leG (a := a) (rx := rx) (rd := rd) hB
  have hn := InG.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkG] at h
  | letE c₁ c₂ =>
    have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl
    rw [h7]
    cases c₁ <;> simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega
  | _ =>
    simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem callOkG_spec {P : ParG} {a rx rd : Nat} {zi : Bool} {ws : List AVG} {B : Box} {s : Nat}
    (h : callOkG P a rx rd zi ws B s = true) :
    ∃ k e, avG ws 0 = .con k ∧ P.T[k.toNat]? = some e ∧ ws.length = P.n ∧ e.zi = false ∧
      xOk (avG ws e.px) B e.B.xl e.B.xh = true ∧ dOk zi (avG ws e.pi) (avG ws e.pl) B e.B.yl e.B.yh = true ∧
      fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yl = true ∧
      fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yh = true ∧
      fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yl = true ∧
      fitsG e (avG ws e.px) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yh = true := by
  unfold callOkG at h
  split at h
  · rename_i k h0
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := h
      exact ⟨k, e, h0, he, g1, g2, g3, g4, g5, g6, g7, g8⟩
    · cases h
  · cases h

/-- The words of a call of the dispatcher are as `entryG` says, for the (x, index, length) of that call. -/
theorem entryG_holds {P : ParG} {e : EntG} {p : LPG} {k l : W} {ws : List W} (hn : ws.length = P.n)
    (h0 : ∀ w, ws[0]? = some w → w = k) (hx : ∀ w, ws[e.px]? = some w → w = p.x)
    (hi : e.zi = false → ∀ w, ws[e.pi]? = some w → w.toInt = p.i.toInt)
    (hl : ∀ w, ws[e.pl]? = some w → w = p.l) (hidx : l.toNat = P.idx) :
    List.Forall₂ (AVG.Holds p) (entryG P k.toNat e) (ws ++ [l]) := by
  refine List.rel_append ?_ (.cons ?_ .nil)
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [hn], fun i hi1 hi' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    split
    · rename_i h; subst h
      show _ = BitVec.ofNat 64 k.toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact h0 _ (List.getElem?_eq_getElem hi')
    · split
      · rename_i h; subst h
        show _ = p.x + 0
        rw [hx _ (List.getElem?_eq_getElem hi')]; exact (BitVec.add_zero _).symm
      · split
        · rename_i h1 h2
          obtain ⟨hz, rfl⟩ := h2
          show _ = p.i.toInt + 0
          rw [hi hz _ (List.getElem?_eq_getElem hi'), Int.add_zero]
        · split
          · rename_i h1 h2 h3; subst h3
            exact hl _ (List.getElem?_eq_getElem hi')
          · trivial
  · show l = BitVec.ofNat 64 P.idx
    rw [← hidx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Runs -/

section
variable {tbl : Table}

/-- **chkLet_sound.** Inside a let-block whose continuation is right for runs of fewer than N steps, an accepted first part's
    runs of N steps cost what the claim allows. -/
theorem chkLet_sound {P : ParG} (hnt : tbl.length = P.nt) {a rx rd : Nat} {zi : Bool} {kont : List AVG → Box → Nat → Bool}
    {c₂ : WCode} {ρo : List W} {p : LPG} :
    ∀ (N : Nat), (∀ n, n < N → ∀ (wsA : List AVG) (ws : List W) (B : Box) (s : Nat) (m : WMem) (W₁ : WSt × WMem),
        kont wsA B s = true → List.Forall₂ (AVG.Holds p) wsA ws → InG B p → WN tbl n (.run c₂ (ws ++ ρo) [], m) W₁ →
        ∃ t, s + t ≤ a + rx * p.x.toNat + rd * p.d ∧ WC tbl t (.run c₂ (ws ++ ρo) [], m) W₁) →
      ∀ {c : WCode} {ρA : List AVG} {ρ : List W} {B : Box} {s : Nat} {m : WMem} {W₁ : WSt × WMem},
      chkLet P a rx rd zi kont c ρA B s = true → List.Forall₂ (AVG.Holds p) ρA ρ → InG B p → (zi = true → p.i = 0) →
      WN tbl N (.run c ρ [(c₂, ρo)], m) W₁ → ∃ t, s + t ≤ a + rx * p.x.toNat + rd * p.d ∧ WC tbl t (.run c ρ [(c₂, ρo)], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hk c ρA ρ B s m W₁ hc hρ hB hz hr
  have hcost := chkLet_cost hc hB
  have hn := InG.not_empty hB
  have hlow := low_leG (a := a) (rx := rx) (rd := rd) hB
  cases hr with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs hr =>
    rename_i n W'
    have hs0 := hs
    cases c with
    | ret o =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      cases he : evalW ρ o with
      | ok ws =>
        simp only [he, Option.some.injEq] at hs; subst hs
        exact glue hnt hs0 (hk n (by omega) _ ws B _ m W₁ hc.2 (evalAG_sound hρ o he) hB hr)
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      | bad => simp [he] at hs
    | letE c₁ c₃ =>
      cases c₁ <;> simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hc
      rename_i o
      simp only [stepW, Option.some.injEq] at hs; subst hs
      have h7 : cost P.nt (.letE (.ret o) c₃) = 7 := rfl
      refine glue hnt hs0 ?_
      cases hr with
      | refl => exact ⟨0, by omega, .refl _⟩
      | step hs hr =>
        rename_i n W'
        have hs1 := hs
        simp only [stepW] at hs
        cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
        · refine glue hnt hs1 ?_
          have := ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (List.rel_append (evalAG_sound hρ o he) hρ) hB hz hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
    | load off i c =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          rcases hc.2 with hneg | hc2
          · have hneg' := negIdx_sound hneg (holds_headG (evalAG_sound hρ i he))
            exact absurd hin.1 (by omega)
          · have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) hz hin hB
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc2 (.cons trivial hρ) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | store off i v c =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw x hb hl he hv
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) hz hin hB
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (.cons trivial (.cons trivial hρ)) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | mop q os c =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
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
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2
              (.cons (mopG_sound (evalAG_sound hρ _ he) hd ha) hρ) hB hz hr)
    | case _ _ _ _ _ => simp [chkLet] at hc
    | ite o c₁ c₃ =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_headG (evalAG_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.1.2 hρ (refineG_sound (t := true) hw hB) hz hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 hρ (refineG_sound (t := false) hw hB) hz hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y => simp [chkLet, hn] at hc

/-- **chkG_sound.** An accepted code's runs cost what the claim allows, if every label's code is accepted. -/
theorem chkG_sound {P : ParG} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : ∀ (k : Nat) (e : EntG), P.T[k]? = some e → chkG P e.a e.rx e.rd e.zi body (entryG P k e) e.B 0 = true) :
    ∀ (N : Nat) {c : WCode} {ρA : List AVG} {ρ : List W} {p : LPG} {B : Box} {s a rx rd : Nat} {zi : Bool} {m : WMem}
      {W₁ : WSt × WMem},
      chkG P a rx rd zi c ρA B s = true → List.Forall₂ (AVG.Holds p) ρA ρ → InG B p → (zi = true → p.i = 0) →
      WN tbl N (.run c ρ [], m) W₁ → ∃ t, s + t ≤ a + rx * p.x.toNat + rd * p.d ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c ρA ρ p B s a rx rd zi m W₁ hc hρ hB hz hr
  have hcost := chkG_cost hc hB
  have hn := InG.not_empty hB
  have hlow := low_leG (a := a) (rx := rx) (rd := rd) hB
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
      have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl
      simp only [chkG, hn, Bool.false_or] at hc
      split at hc
      · rename_i o
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [stepW, Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        cases hr with
        | refl => exact ⟨0, by omega, .refl _⟩
        | step hs hr =>
          rename_i n W'
          have hs1 := hs
          simp only [stepW] at hs
          cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
          · refine glue hnt hs1 ?_
            have := ih n (by omega) hc.2 (List.rel_append (evalAG_sound hρ o he) hρ) hB hz hr
            rw [h7, Nat.add_assoc s 7]; exact this
          · exact glue hnt hs1 (ended rfl hr (by omega))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [stepW, Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        rw [h7]
        exact chkLet_sound (c₂ := c₂) (ρo := ρ) hnt n
          (fun n' hn' wsA ws B' s' m' W' hkt hws hB' hr' => ih n' (by omega) hkt (List.rel_append hws hρ) hB' hz hr')
          hc.2 hρ hB hz hr
    | load off i c =>
      simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) hz hin hB
          exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial hρ) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | store off i v c =>
      simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw x hb hl he hv
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) hz hin hB
          exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial (.cons trivial hρ)) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | mop q os c =>
      simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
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
            exact glue hnt hs0 (ih n (by omega) hc.2 (.cons (mopG_sound (evalAG_sound hρ _ he) hd ha) hρ) hB hz hr)
    | case _ _ _ _ _ => simp [chkG] at hc
    | ite o c₁ c₂ =>
      simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_headG (evalAG_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) hc.1.2 hρ (refineG_sound (t := true) hw hB) hz hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 hρ (refineG_sound (t := false) hw hB) hz hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y =>
      simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hl⟩, hcall⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i l ws hf hy
        have hlv := holds_headG (evalAG_sound hρ f hf)
        have hidx : l.toNat = P.idx := by
          split at hl
          · rename_i l' hl'
            rw [hl'] at hlv
            rw [show l = l' from hlv]; exact of_decide_eq_true hl
          · cases hl
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        have hws := evalAG_sound hρ y hy
        obtain ⟨k, e, g0, ge, gn, gz, gx, gd, c1, c2, c3, c4⟩ := callOkG_spec hcall
        obtain ⟨x', hx1, hx2, hx3, hx4⟩ := x_val (pos := e.px) gx hB (fun w hw => holds_avG hws e.px hw)
        obtain ⟨ne1, ne2⟩ := dOk_ne gd
        obtain ⟨d1, d2, d3, d4⟩ := d_val (x' := x') gd hB hz (holds_getD hws e.pi ne1) (holds_getD hws e.pl ne2)
        have hent : List.Forall₂ (AVG.Holds ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0⟩) (entryG P k.toNat e) (ws ++ [l]) :=
          entryG_holds (by rw [← hws.length_eq]; exact gn)
            (fun w hw => by have := holds_avG hws 0 hw; rw [g0] at this; exact this)
            hx1 (fun _ w hw => by simp only [hw, Option.getD_some]) (fun w hw => by simp only [hw, Option.getD_some]) hidx
        have hB2 : InG e.B ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0⟩ := ⟨hx2, hx3, d1, d2⟩
        obtain ⟨t, t1, t2⟩ := ih n (by omega) (hT _ e ge) hent hB2 (fun h => by rw [gz] at h; cases h) hr
        have hin := fits_insideG gx d4 c1 c2 c3 c4 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
        dsimp only at t1
        rw [hx4, d3] at t1
        exact ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs

theorem labelsG_spec {P : ParG} {body : WCode} : ∀ {es : List EntG} {k : Nat}, labelsG P body es k = true →
    ∀ (i : Nat) (e : EntG), es[i]? = some e → chkG P e.a e.rx e.rd e.zi body (entryG P (k + i) e) e.B 0 = true
  | [], _, _, i, e, he => by simp at he
  | e₀ :: es, k, h, i, e, he => by
    simp only [labelsG, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; exact h.1
    | succ i =>
      have := labelsG_spec h.2 i e (by simpa using he)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

/-- **cheap_labelG.** If the checker accepts every label, then from label k, with (x, d) in its box, every run costs at most
    a + rx * x + rd * d. -/
theorem cheap_labelG {P : ParG} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsG P body P.T 0 = true) {k : Nat} {e : EntG} (he : P.T[k]? = some e) {p : LPG} {ρ : List W}
    (hρ : List.Forall₂ (AVG.Holds p) (entryG P k e) ρ) (hB : InG e.B p) (hz : e.zi = true → p.i = 0) (m : WMem) :
    Cheap tbl (e.a + e.rx * p.x.toNat + e.rd * p.d) (.run body ρ [], m) := by
  have hT' : ∀ (k : Nat) (e : EntG), P.T[k]? = some e → chkG P e.a e.rx e.rd e.zi body (entryG P k e) e.B 0 = true :=
    fun k e he => by have := labelsG_spec hT k e he; rwa [Nat.zero_add] at this
  intro N W₁ hr
  obtain ⟨t, t1, t2⟩ := chkG_sound hnt hbody hT' N (hT' k e he) hρ hB hz hr
  exact ⟨t, by omega, t2⟩

/-! ## The code before the first call -/

/-- Follow the main code to its call of the dispatcher: the price, the callee's word, the argument's words. No test is allowed
    on the way. -/
def leadG (P : ParG) : WCode → List AVG → Nat → Option (Nat × List AVG × List AVG)
  | .letE c₁ c₂, ρ, s =>
    match c₁ with
    | .ret o => leadG P c₂ (evalAG ρ o ++ ρ) (s + (7 + cost P.nt (.ret o)))
    | _ => none
  | .load off i c, ρ, s => leadG P c (.top :: ρ) (s + cost P.nt (.load off i c))
  | .mop q os c, ρ, s => leadG P c (mopG P.xoff q (evalAG ρ (catOf os)) :: ρ) (s + cost P.nt (.mop q os c))
  | .app f x, ρ, s => some (s + cost P.nt (.app f x), evalAG ρ f, evalAG ρ x)
  | _, _, _ => none

/-- The main code's n₀ words, nothing known of them but that word lj is the length. -/
def mainG (n₀ lj : Nat) : List AVG := (List.range n₀).map fun i => if i = lj then .len else .top

/-- The price of the main code, its first label and the first x. The first label's claim has no index word (D-ZERO), its x is
    a constant, and its length word is the main code's word lj. -/
def startG (P : ParG) (main : WCode) (n₀ lj : Nat) : Option (Nat × Nat × W) :=
  match leadG P main (mainG n₀ lj) 0 with
  | some (s, f, ws) =>
    match avG f 0, avG ws 0 with
    | .con l, .con k =>
      match P.T[k.toNat]? with
      | some e =>
        match avG ws e.px, avG ws e.pl with
        | .con w1, .len => if l.toNat = P.idx ∧ ws.length = P.n ∧ e.zi = true then some (s, k.toNat, w1) else none
        | _, _ => none
      | none => none
    | _, _ => none
  | none => none

theorem leadG_mono {P : ParG} {fA wsA : List AVG} {s' : Nat} : ∀ (c : WCode) {ρA : List AVG} {s : Nat},
    leadG P c ρA s = some (s', fA, wsA) → s + cost P.nt c ≤ s'
  | .letE c₁ c₂, ρA, s, h => by
    cases c₁ <;> simp only [leadG, reduceCtorEq] at h
    have := leadG_mono c₂ h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | .load off i c, ρA, s, h => by simp only [leadG] at h; have := leadG_mono c h; omega
  | .mop q os c, ρA, s, h => by simp only [leadG] at h; have := leadG_mono c h; omega
  | .app f x, ρA, s, h => by simp only [leadG, Option.some.injEq, Prod.mk.injEq] at h; omega
  | .ret _, _, _, h => by simp [leadG] at h
  | .store _ _ _ _, _, _, h => by simp [leadG] at h
  | .ite _ _ _, _, _, h => by simp [leadG] at h
  | .case _ _ _ _ _, _, _, h => by simp [leadG] at h

theorem leadG_sound {P : ParG} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body)) {p : LPG}
    {B s' : Nat} {fA wsA : List AVG} (hf : ∀ l, List.Forall₂ (AVG.Holds p) fA [l] → l.toNat = P.idx)
    (hB : ∀ ws l m, l.toNat = P.idx → List.Forall₂ (AVG.Holds p) wsA ws → Cheap tbl B (.run body (ws ++ [l]) [], m)) :
    ∀ (c : WCode) {ρA : List AVG} {ρ : List W} {s n : Nat} {m : WMem} {W₁ : WSt × WMem}, leadG P c ρA s = some (s', fA, wsA) →
      List.Forall₂ (AVG.Holds p) ρA ρ → WN tbl n (.run c ρ [], m) W₁ → ∃ t, s + t ≤ s' + B ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro c
  induction c with
  | ret _ => intro _ _ _ _ _ _ h; simp [leadG] at h
  | store _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [leadG] at h
  | ite _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [leadG] at h
  | case _ _ _ _ _ _ _ => intro _ _ _ _ _ _ h; simp [leadG] at h
  | letE c₁ c₂ _ ih =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := leadG_mono _ h
    cases c₁ <;> simp only [leadG, reduceCtorEq] at h
    rename_i o _
    have hc2 := leadG_mono _ h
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
          have := ih h (List.rel_append (evalAG_sound hρ o he) hρ) hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
  | load off i c ih =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := leadG_mono _ h
    simp only [leadG] at h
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
    have hcost := leadG_mono _ h
    simp only [leadG] at h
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
            exact glue hnt hs0 (ih h (.cons (mopG_sound (evalAG_sound hρ _ he) hd ha) hρ) hr)
  | app f y =>
    intro ρA ρ s n m W₁ h hρ hr
    have hcost := leadG_mono _ h
    simp only [leadG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr with
    | refl => exact ⟨0, by omega, .refl _⟩
    | step hs hr =>
      have hs0 := hs
      simp only [stepW] at hs
      split at hs
      · rename_i l ws he hy
        have hidx := hf l (evalAG_sound hρ f he)
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        obtain ⟨t, t1, t2⟩ := hB ws l m hidx (evalAG_sound hρ y hy) _ _ hr
        exact glue hnt hs0 ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · cases hs

/-- The main code's words are as `mainG` says, with the length its word lj. -/
theorem mainG_holds {n₀ lj : Nat} {ρ₀ : List W} (hn : ρ₀.length = n₀) (x : W) :
    List.Forall₂ (AVG.Holds ⟨x, 0, ρ₀[lj]?.getD 0⟩) (mainG n₀ lj) ρ₀ := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [mainG, hn], fun i hi hi' => ?_⟩
  simp only [mainG, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  split
  · rename_i h
    show ρ₀[i] = ρ₀[lj]?.getD 0
    rw [← h, List.getElem?_eq_getElem hi', Option.getD_some]
  · trivial

/-- **cheap_mainG.** The bound for a whole program: the main code's price, and the claim of its first label at its first x
    and at d = the length word's toInt (the index 0). -/
theorem cheap_mainG {P : ParG} (hnt : tbl.length = P.nt) {body main : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsG P body P.T 0 = true) {n₀ lj s k : Nat} {w1 : W} (hstart : startG P main n₀ lj = some (s, k, w1)) {e : EntG}
    (he : P.T[k]? = some e) {ρ₀ : List W} (hn : ρ₀.length = n₀) (hB : InG e.B ⟨w1, 0, ρ₀[lj]?.getD 0⟩) (m : WMem) :
    Cheap tbl (s + (e.a + e.rx * w1.toNat + e.rd * (LPG.mk w1 0 (ρ₀[lj]?.getD 0)).d)) (.run main ρ₀ [], m) := by
  unfold startG at hstart
  split at hstart
  · rename_i s' fA wsA hl
    split at hstart
    · rename_i l k' hf h0
      split at hstart
      · rename_i e' he'
        split at hstart
        · rename_i w1' hp1 hp2
          split at hstart
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hstart
            obtain ⟨rfl, rfl, rfl⟩ := hstart
            have hee : e = e' := by rw [he] at he'; exact Option.some.inj he'
            subst hee
            intro N W₁ hr
            have hρ := mainG_holds (lj := lj) hn w1'
            obtain ⟨t, t1, t2⟩ := leadG_sound hnt hbody (p := ⟨w1', 0, ρ₀[lj]?.getD 0⟩)
              (B := e.a + e.rx * w1'.toNat + e.rd * (LPG.mk w1' 0 (ρ₀[lj]?.getD 0)).d)
              (fun l₁ h => by have := holds_avG h 0 rfl; rw [hf] at this; rw [show l₁ = l from this]; exact hcond.1)
              (fun ws l₁ m hidx hws => cheap_labelG hnt hbody hT he
                (entryG_holds (by rw [← hws.length_eq]; exact hcond.2.1)
                  (fun w hw => by have := holds_avG hws 0 hw; rw [h0] at this; exact this)
                  (fun w hw => by have := holds_avG hws e.px hw; rw [hp1] at this; exact this)
                  (fun hz => by rw [hcond.2.2] at hz; cases hz)
                  (fun w hw => by have := holds_avG hws e.pl hw; rw [hp2] at this; exact this) hidx) hB (fun _ => rfl) m)
              main hl hρ hr
            exact ⟨t, by omega, t2⟩
          · cases hstart
        · cases hstart
      · cases hstart
    · cases hstart
  · cases hstart

end

end Brownfield.NSG
