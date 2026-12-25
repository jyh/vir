/-
  STATUS-vir row 1010, PRICE-STEPS-DN arm C, STEP 1 (a baseline, built before any rule changes): StepsCheckL.lean and
  StepsCheckK.lean merged into one standalone copy under new names (mk_g0.py: L's text, with K's `negIdx`, `chkLet`, `chkG`
  (let-blocks, FAULT leaves, D-STORE) and their proofs in place of `chkG` and `chkG_sound`; every name by a fixed map, L to G).
  Nothing proved elsewhere is edited.
  STEP 2 (PRICE-STEPS-DN ADDENDUM 1 and 2): the word x is replaced by a second gap measure g. Tracked words: I and L (g's index,
  read at 32 bits, and its bound) beside d's i and l. g = toNat (L.toInt - I32 I), I32 w = (w.setWidth 32).toInt; the box is over
  (g, d). G-MOP: `chk.addNsw.w32 [gi c, con k]` is `gi (c + I32 k)`, `sext.p32_64 [gi c]` is `gs c`, `ofInt.w64 [gl]` is `gl`;
  G-TEST: `cmp.slt.w64 [gs c, gl]` (0 ≤ c) is the truth of g ≥ c + 1; G-CALL mirrors D-CALL (`goff`/`gOk`/`gcut`). `zi` means
  that BOTH indexes are 0 at entry; a `zi` label may be called by a `zi` caller that passes `con 0` at both index places.
  STEP 3 (PRICE-STEPS-DN ADDENDUM 3, the fix): (F1) the measure is g = toNat (⌈(L.toInt - I32 I) / k⌉), k ≥ 1 a field of
  ParG (`cdiv`: Int's `/`, which is `Int.ediv`, floor for k > 0, of x + k - 1); k = 1 gives the old g back (`LPG.g_one`).
  G-MOP unchanged (`gi` keeps the raw 32-bit offset). G-TEST: `cmp.slt.w64 [gs c, gl]` with 0 ≤ c and k ∣ c is the truth of
  g ≥ c / k + 1 (= ⌈(c + 1) / k⌉; k ∣ c makes it a truth value, not only a one-sided bound). G-CALL: `gOk` asks 0 ≤ c, k ∣ c,
  c / k ≤ the caller's low end, l + c / k ≤ it, the caller's high end ≤ h + c / k; `gcut` is c / k. (F2) `startG` accepts a
  constant `con w` at the first label's bound place and reads L as w (`boundG`); `cheap_mainG` states the bound at that L.
-/
import Brownfield.StepsCheck2

namespace Brownfield.NSG
open VIRC S3 K7 Brownfield.NS Brownfield.NS2

/-! ## What is known of a word -/

/-- A word read as a signed 32-bit number. -/
def I32 (w : W) : Int := (w.setWidth 32 : BitVec 32).toInt

theorem I32_zero : I32 0 = 0 := by decide

/-- ⌈x / k⌉ for k > 0: Int's `/` (`Int.ediv`, the floor for a positive divisor) of x + k - 1. -/
def cdiv (x : Int) (k : Nat) : Int := (x + k - 1) / k

theorem cdiv_one (x : Int) : cdiv x 1 = x := by simp [cdiv]

/-- G-TEST's arithmetic: where k divides c, x ≥ c + 1 iff ⌈x / k⌉ ≥ c / k + 1. -/
theorem cdiv_test {x c : Int} {k : Nat} (hk : 0 < k) (hc : c % k = 0) : c + 1 ≤ x ↔ c / k + 1 ≤ cdiv x k := by
  have e := Int.emod_add_ediv_mul c k
  rw [hc, Int.zero_add] at e
  unfold cdiv
  rw [Int.le_ediv_iff_mul_le (c := (k : Int)) (by omega), Int.add_mul, Int.one_mul, e]
  omega

/-- G-CALL's arithmetic: where k divides c, ⌈(x - c) / k⌉ = ⌈x / k⌉ - c / k. -/
theorem cdiv_sub {x c : Int} {k : Nat} (hk : 0 < k) (hc : c % k = 0) : cdiv (x - c) k = cdiv x k - c / k := by
  have e := Int.emod_add_ediv_mul c k
  rw [hc, Int.zero_add] at e
  unfold cdiv
  rw [show x - c + (k : Int) - 1 = (x + k - 1) + (-(c / k)) * k by rw [Int.neg_mul, e]; omega,
    Int.add_mul_ediv_right _ _ (c := (k : Int)) (by omega)]
  omega

/-- The tracked words: g's index I (read at 32 bits) and its bound L; d's index i and length l; g's unit k (ParG's). -/
structure LPG where
  I : W
  L : W
  i : W
  l : W
  k : Nat

/-- g: the gap from the 32-bit index I up to the bound L, in units of k, rounded up. -/
def LPG.g (p : LPG) : Nat := (cdiv (p.L.toInt - I32 p.I) p.k).toNat

/-- d: the cells left from the index to the length. -/
def LPG.d (p : LPG) : Nat := (p.l.toInt - p.i.toInt).toNat

theorem LPG.g_le (p : LPG) : p.g ≤ 2 ^ 64 := by
  have h1 : p.L.toInt < 2 ^ 63 := BitVec.toInt_lt
  have h2 : -2 ^ 31 ≤ I32 p.I := by unfold I32; exact BitVec.le_toInt _
  have h3 : cdiv (p.L.toInt - I32 p.I) p.k < 18446744073709551617 := by
    unfold cdiv
    rcases Nat.eq_zero_or_pos p.k with hk | hk
    · rw [hk]; simp
    · rw [Int.ediv_lt_iff_lt_mul (c := (p.k : Int)) (by omega)]; omega
  unfold LPG.g
  omega

/-- k = 1 gives the old g back. -/
theorem LPG.g_one (I L i l : W) : (LPG.mk I L i l 1).g = (L.toInt - I32 I).toNat := by
  show (cdiv (L.toInt - I32 I) 1).toNat = _
  rw [cdiv_one]

theorem LPG.d_le (p : LPG) : p.d ≤ 2 ^ 64 := by
  have h1 : p.l.toInt < 2 ^ 63 := BitVec.toInt_lt
  have h2 : -2 ^ 63 ≤ p.i.toInt := BitVec.le_toInt p.i
  unfold LPG.d
  omega

/-- With the index 0, d is the length's toNat (as an Int). -/
theorem LPG.d_zero (I L l : W) (k : Nat) : (LPG.mk I L 0 l k).d = l.toInt.toNat := by
  simp [LPG.d]

/-- With the index 0, g is ⌈the bound's toInt / k⌉'s toNat. -/
theorem LPG.g_zero (L i l : W) (k : Nat) : (LPG.mk 0 L i l k).g = (cdiv L.toInt k).toNat := by
  show (cdiv (L.toInt - I32 0) k).toNat = (cdiv L.toInt k).toNat
  rw [I32_zero, Int.sub_zero]

/-- (g, d) is in the box. -/
abbrev InG (B : Box) (p : LPG) : Prop := B.xl ≤ p.g ∧ p.g ≤ B.xh ∧ B.yl ≤ p.d ∧ p.d ≤ B.yh

/-- `top`: nothing. `con c`: it is c. `rng n a b`: the truth value of "a ≤ g ≤ b", negated if n.
    `idx c`: its toInt is the index's plus c. `len`: it is the length word.
    `gi c`: read at 32 bits it is I's plus c. `gs c`: its toInt is I's 32-bit number plus c. `gl`: it is the bound word L. -/
inductive AVG
  | top
  | con (c : W)
  | rng (n : Bool) (a b : Nat)
  | idx (c : Int)
  | len
  | gi (c : Int)
  | gs (c : Int)
  | gl

def AVG.Holds (p : LPG) : AVG → W → Prop
  | .top, _ => True
  | .con c, w => w = c
  | .rng n a b, w => w = boolW (n ^^ decide (a ≤ p.g ∧ p.g ≤ b))
  | .idx c, w => w.toInt = p.i.toInt + c
  | .len, w => w = p.l
  | .gi c, w => I32 w = I32 p.I + c
  | .gs c, w => w.toInt = I32 p.I + c
  | .gl, w => w = p.L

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
  | .add, .gl, .con d => if d = 0 then .gl else .top
  | .sub, .gl, .con d => if d = 0 then .gl else .top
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

/-- G-MOP and G-TEST: a checked 32-bit add of a constant to g's index (G1); its sign extension (G2); `ofInt.w64` of the bound
    (G3) or of a constant; the slt test of the extended index (plus c ≥ 0, k ∣ c) against the bound, which is the truth of
    g ≥ c / k + 1 (G4, `cdiv_test`). Everything else is unknown. -/
def mopG (k : Nat) : VIRL2.MOp → List AVG → AVG
  | .chk .addNsw .w32, [.gi c, .con d] => .gi (c + I32 d)
  | .sext .p32_64, [.gi c] => .gs c
  | .ofInt .w64, [.gl] => .gl
  | .ofInt .w64, [.con c] => .con c
  | .cmp .slt .w64, [.gs c, .gl] =>
    if 0 ≤ c ∧ 0 < k ∧ c % (k : Int) = 0 then .rng false ((c / k).toNat + 1) (2 ^ 64) else .top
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

/-- g's index offset: `gi c`; or (G-ZERO) a constant k, read at 32 bits, when the claim's indexes are 0. -/
def goff (zi : Bool) : AVG → Option Int
  | .gi c => some c
  | .con k => if zi = true then some (I32 k) else none
  | _ => none

/-- The word is known to be 0. -/
def isCon0 : AVG → Bool
  | .con c => decide (c = 0)
  | _ => false

/-! ## The checker -/

/-- A label's claim: g is its word pL's toInt less its word pI's 32-bit number; d is its word pl's toInt less its word pi's;
    with (g, d) in the box B, every run costs at most a + rx * g + rd * d. If zi, both index words are 0 at entry. -/
structure EntG where
  pI : Nat
  pL : Nat
  pi : Nat
  pl : Nat
  zi : Bool
  a : Nat
  rx : Nat
  rd : Nat
  B : Box

/-- What does not change during a check: StepsCheck's four, an arm that can be turned off (a control), and g's unit k (k ≥ 1;
    G-TEST and G-CALL refuse k = 0). -/
structure ParG where
  nt : Nat
  idx : Nat
  n : Nat
  T : List EntG
  dload : Bool
  k : Nat

/-- G-CALL: the callee's index is the caller's plus c (0 ≤ c, k ∣ c, c / k ≤ g's low end), its bound word is the caller's, and
    its g, the caller's less c / k (`cdiv_sub`), lands in [l, h]. -/
def gOk (k : Nat) (zi : Bool) (vI vL : AVG) (B : Box) (l h : Nat) : Bool :=
  match goff zi vI, vL with
  | some c, .gl => decide (0 ≤ c) && decide (0 < k) && decide (c % (k : Int) = 0) && decide ((c / k).toNat ≤ B.xl) &&
      decide (l + (c / k).toNat ≤ B.xl) && decide (B.xh ≤ h + (c / k).toNat)
  | _, _ => false

/-- How much g goes down in a call: c / k. -/
def gcut (k : Nat) (zi : Bool) (vI : AVG) : Nat := ((goff zi vI).getD 0 / (k : Int)).toNat

/-- A `zi` callee: only from a `zi` caller that passes 0 at both index places. -/
def ziOk (zi : Bool) (e : EntG) (ws : List AVG) : Bool :=
  !e.zi || (zi && isCon0 (avG ws e.pi) && isCon0 (avG ws e.pI))

/-- D-CALL: the callee's index is the caller's plus c (0 ≤ c ≤ d's low end), its length word is the caller's, and its d, the
    caller's less c, lands in [l, h]. -/
def dOk (zi : Bool) (vi vl : AVG) (B : Box) (l h : Nat) : Bool :=
  match ioff zi vi, vl with
  | some c, .len => decide (0 ≤ c) && decide (c.toNat ≤ B.yl) && decide (l + c.toNat ≤ B.yl) && decide (B.yh ≤ h + c.toNat)
  | _, _ => false

/-- How much d goes down in a call. -/
def dcut (zi : Bool) (vi : AVG) : Nat := ((ioff zi vi).getD 0).toNat

/-- At the caller's corner (X, D), the callee's claim and the price so far fit in the caller's claim. -/
def fitsG (e : EntG) (gc dc a rx rd s X D : Nat) : Bool :=
  decide (s + e.a + e.rx * (X - gc) + e.rd * (D - dc) ≤ a + rx * X + rd * D)

/-- The dispatcher is called with label k, at the price s so far: k's claim is not `zi` (or is called as `ziOk` says), its g and
    d land in its box, and it fits at the four corners. -/
def callOkG (P : ParG) (a rx rd : Nat) (zi : Bool) (ws : List AVG) (B : Box) (s : Nat) : Bool :=
  match avG ws 0 with
  | .con k =>
    match P.T[k.toNat]? with
    | some e =>
      decide (ws.length = P.n) && ziOk zi e ws && gOk P.k zi (avG ws e.pI) (avG ws e.pL) B e.B.xl e.B.xh &&
        dOk zi (avG ws e.pi) (avG ws e.pl) B e.B.yl e.B.yh &&
        fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yl &&
        fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yh &&
        fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yl &&
        fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yh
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
      chkLet P a rx rd zi kont c (mopG P.k q (evalAG ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))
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
      chkG P a rx rd zi c (mopG P.k q (evalAG ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))
termination_by structural c

/-- The dispatcher's words at label k: the label, g's index (0 if zi) and bound, d's index (0 if zi) and length at their places,
    nothing known of the others; then its own index. -/
def entryG (P : ParG) (k : Nat) (e : EntG) : List AVG :=
  (List.range P.n).map (fun i => if i = 0 then .con (BitVec.ofNat 64 k)
    else if i = e.pI then (if e.zi = true then .con 0 else .gi 0)
    else if i = e.pL then .gl
    else if i = e.pi then (if e.zi = true then .con 0 else .idx 0)
    else if i = e.pl then .len else .top) ++ [.con (BitVec.ofNat 64 P.idx)]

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
    have h' : w = boolW (n ^^ decide (a ≤ p.g ∧ p.g ≤ b)) := h
    subst h'
    show _ = boolW (!n ^^ decide (a ≤ p.g ∧ p.g ≤ b))
    cases n <;> cases decide (a ≤ p.g ∧ p.g ≤ b) <;> rfl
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
  · rename_i d
    obtain rfl : a = p.L := hu
    obtain rfl : b = d := hv
    split
    · rename_i hd; subst hd
      obtain ⟨h1, h2⟩ := chk_ok (show VIRC.chk (p.L.toInt + (0 : W).toInt) = .ok [w] from h)
      simp only [List.cons.injEq, and_true] at h1
      show w = p.L
      apply BitVec.eq_of_toInt_eq
      rw [h1, h2]; simp
    · trivial
  · rename_i d
    obtain rfl : a = p.L := hu
    obtain rfl : b = d := hv
    split
    · rename_i hd; subst hd
      obtain ⟨h1, h2⟩ := chk_ok (show VIRC.chk (p.L.toInt - (0 : W).toInt) = .ok [w] from h)
      simp only [List.cons.injEq, and_true] at h1
      show w = p.L
      apply BitVec.eq_of_toInt_eq
      rw [h1, h2]; simp
    · trivial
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

theorem rng_holdsG {p : LPG} {n b : Bool} {a c : Nat} (h : b = (n ^^ decide (a ≤ p.g ∧ p.g ≤ c))) :
    (AVG.rng n a c).Holds p (boolW b) :=
  congrArg boolW h

/-! ### The four word facts G-MOP needs (probes/steps2/GProbe.lean, green at bf-1243), copied with their proofs -/

theorem g1_addNsw {x d : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.bits .w32, .bits .w32] [x, d] = some cs) (hr : (VIRL2.MOp.chk .addNsw .w32).apply cs = some r) :
    ((encW r).setWidth 32 : BitVec 32).toInt = (x.setWidth 32 : BitVec 32).toInt + (d.setWidth 32 : BitVec 32).toInt := by
  obtain ⟨y, z, he, rfl⟩ := decWL_bin hd
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [VIRL2.MOp.apply, VIRL2.Const.asBits, VIRL2.Chk.ap, VIRL2.fitsS, dite_true, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def] at hr
  split at hr
  · rename_i hf
    simp only [Option.bind_some, Option.some.injEq] at hr
    subst hr
    show ((BitVec.setWidth 64 (BitVec.setWidth 32 x + BitVec.setWidth 32 d : BitVec 32)).setWidth 32 : BitVec 32).toInt = _
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, BitVec.toInt_add]
    have h31 : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
    have hm : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
    simp only [VIRL2.Width.n, decide_eq_true_eq, h31] at hf
    apply Int.bmod_eq_of_le <;> simp only [hm] <;> omega
  · simp at hr

theorem g2_sext {x : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.bits .w32] [x] = some cs) (hr : (VIRL2.MOp.sext .p32_64).apply cs = some r) :
    (encW r).toInt = (x.setWidth 32 : BitVec 32).toInt := by
  obtain ⟨y, he, rfl⟩ := decWL_un hd
  simp only [List.cons.injEq, and_true] at he
  subst he
  simp only [VIRL2.MOp.apply, VIRL2.Const.asBits, VIRL2.WPair.lo, VIRL2.WPair.hi, dite_true, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.some.injEq] at hr
  subst hr
  simp only [encW, VIRL2.Width.n, BitVec.setWidth_eq]
  exact BitVec.toInt_signExtend_of_le (by omega)

theorem g3_ofInt {w : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.int] [w] = some cs) (hr : (VIRL2.MOp.ofInt .w64).apply cs = some r) : encW r = w := by
  simp only [decWL, decW, Option.bind_some, Option.map_some, Option.some.injEq] at hd
  subst hd
  simp only [VIRL2.MOp.apply, Option.some.injEq] at hr
  subst hr
  simp only [encW, VIRL2.Width.n, BitVec.setWidth_eq]
  exact BitVec.ofInt_toInt

theorem g4_slt {s l : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.bits .w64, .bits .w64] [s, l] = some cs) (hr : (VIRL2.MOp.cmp .slt .w64).apply cs = some r) :
    encW r = boolW (decide (s.toInt < l.toInt)) := by
  obtain ⟨y, z, he, rfl⟩ := decWL_bin hd
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [VIRL2.MOp.apply, VIRL2.Const.asBits, dite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at hr
  subst hr
  simp only [encW, VIRL2.Cmp.ap, VIRL2.Width.n, BitVec.setWidth_eq, BitVec.slt]

/-- **mopG_sound.** An operation's answer is as the abstract one says. -/
theorem mopG_sound {p : LPG} {k : Nat} {q : VIRL2.MOp} {vs : List AVG} {xs : List W} {cs : List VIRL2.Const}
    {r : VIRL2.Const} (hk : p.k = k) (h : List.Forall₂ (AVG.Holds p) vs xs) (hd : decWL q.args xs = some cs)
    (hr : q.apply cs = some r) :
    (mopG k q vs).Holds p (encW r) := by
  subst hk
  have two : ∀ {u v : AVG}, vs = [u, v] → ∃ y z : W, xs = [y, z] ∧ u.Holds p y ∧ v.Holds p z := by
    rintro u v rfl
    cases h with
    | cons h1 h => cases h with
      | cons h2 h => cases h with
        | nil => exact ⟨_, _, rfl, h1, h2⟩
  have one : ∀ {u : AVG}, vs = [u] → ∃ y : W, xs = [y] ∧ u.Holds p y := by
    rintro u rfl
    cases h with
    | cons h1 h => cases h with
      | nil => exact ⟨_, rfl, h1⟩
  unfold mopG
  split
  · rename_i c d
    obtain ⟨y, z, rfl, h1, h2⟩ := two rfl
    have e1 : I32 (encW r) = I32 y + I32 z := g1_addNsw hd hr
    have h1' : I32 y = I32 p.I + c := h1
    have h2' : z = d := h2
    rw [h2'] at e1
    show I32 (encW r) = I32 p.I + (c + I32 d)
    omega
  · rename_i c
    obtain ⟨y, rfl, h1⟩ := one rfl
    have e1 : (encW r).toInt = I32 y := g2_sext hd hr
    have h1' : I32 y = I32 p.I + c := h1
    show (encW r).toInt = I32 p.I + c
    omega
  · obtain ⟨y, rfl, h1⟩ := one rfl
    have e1 : encW r = y := g3_ofInt hd hr
    show encW r = p.L
    rw [e1]; exact h1
  · rename_i c
    obtain ⟨y, rfl, h1⟩ := one rfl
    have e1 : encW r = y := g3_ofInt hd hr
    show encW r = c
    rw [e1]; exact h1
  · rename_i c
    split
    · rename_i hc
      obtain ⟨y, z, rfl, h1, h2⟩ := two rfl
      have e1 : encW r = boolW (decide (y.toInt < z.toInt)) := g4_slt hd hr
      have h1' : y.toInt = I32 p.I + c := h1
      have h2' : z = p.L := h2
      rw [h2'] at e1
      rw [e1]
      refine rng_holdsG ?_
      rw [Bool.false_xor, decide_eq_decide]
      have hg := p.g_le
      have key := cdiv_test (x := p.L.toInt - I32 p.I) hc.2.1 hc.2.2
      have hm : 0 ≤ c / (p.k : Int) := Int.ediv_nonneg hc.1 (by omega)
      unfold LPG.g at hg ⊢
      constructor
      · intro hlt
        have := key.mp (by omega)
        omega
      · intro hge
        have := key.mpr (by omega)
        omega
    · trivial
  · trivial

theorem InG.setg {B : Box} {p : LPG} {l h : Nat} (hB : InG B p) (h1 : l ≤ p.g) (h2 : p.g ≤ h) :
    InG (B.set false l h) p :=
  ⟨h1, h2, hB.2.2.1, hB.2.2.2⟩

theorem InG.setd {B : Box} {p : LPG} {l h : Nat} (hB : InG B p) (h1 : l ≤ p.d) (h2 : p.d ≤ h) : InG (B.set true l h) p :=
  ⟨hB.1, hB.2.1, h1, h2⟩

theorem InG.not_empty {B : Box} {p : LPG} (h : InG B p) : B.empty = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 : ¬ B.xh < B.xl := by omega
  have a2 : ¬ B.yh < B.yl := by omega
  simp only [Box.empty, a1, a2, decide_false, Bool.or_false]

theorem low_leG {a rx rd : Nat} {B : Box} {p : LPG} (h : InG B p) : low a rx rd B ≤ a + rx * p.g + rd * p.d := by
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
    have hp : (t ^^ n) = decide (a ≤ p.g ∧ p.g ≤ b) := by
      have := boolW_inj (show boolW t = boolW (n ^^ decide (a ≤ p.g ∧ p.g ≤ b)) from h)
      rw [this]; cases n <;> simp
    have g1 := hB.1
    have g2 := hB.2.1
    simp only [refineG]
    split
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      exact hB.setg (by omega) (by omega)
    · rename_i ht
      rw [hp, decide_eq_true_eq] at ht
      split
      · exact hB.setg (by omega) (by omega)
      · split
        · exact hB.setg (by omega) (by omega)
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

theorem goff_sound {p : LPG} {zi : Bool} {v : AVG} {w : W} {c : Int} (h : goff zi v = some c) (hv : v.Holds p w)
    (hz : zi = true → p.I = 0) : I32 w = I32 p.I + c := by
  cases v with
  | gi c' => simp only [goff, Option.some.injEq] at h; subst h; exact hv
  | con k =>
    simp only [goff] at h
    split at h
    · rename_i hzi
      simp only [Option.some.injEq] at h; subst h
      have hw : w = k := hv
      rw [hz hzi, I32_zero, hw, Int.zero_add]
    · cases h
  | _ => simp [goff] at h

theorem isCon0_sound {p : LPG} {v : AVG} {w : W} (h : isCon0 v = true) (hv : v.Holds p w) : w = 0 := by
  cases v <;> simp only [isCon0, Bool.false_eq_true, decide_eq_true_eq] at h
  subst h; exact hv

theorem ziOk_spec {zi : Bool} {e : EntG} {ws : List AVG} (h : ziOk zi e ws = true) (hz : e.zi = true) :
    isCon0 (avG ws e.pi) = true ∧ isCon0 (avG ws e.pI) = true := by
  simp only [ziOk, hz, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-! ## The four corners decide -/

theorem dOk_ne {zi : Bool} {vi vl : AVG} {B : Box} {l h : Nat} (hok : dOk zi vi vl B l h = true) :
    vi ≠ .top ∧ vl ≠ .top := by
  unfold dOk at hok
  split at hok
  · rename_i c hc
    refine ⟨fun h => ?_, fun h => AVG.noConfusion h⟩
    subst h; simp [ioff] at hc
  · cases hok

theorem gOk_ne {k : Nat} {zi : Bool} {vI vL : AVG} {B : Box} {l h : Nat} (hok : gOk k zi vI vL B l h = true) :
    vI ≠ .top ∧ vL ≠ .top := by
  unfold gOk at hok
  split at hok
  · rename_i c hc
    refine ⟨fun h => ?_, fun h => AVG.noConfusion h⟩
    subst h; simp [goff] at hc
  · cases hok

/-- A callee's d: the caller's less c, in the callee's interval, and c is at most the box's low end. -/
theorem d_val {zi : Bool} {vi vl : AVG} {B : Box} {p : LPG} {l h : Nat} {I' L' i' l' : W}
    (hok : dOk zi vi vl B l h = true) (hB : InG B p) (hz : zi = true → p.i = 0)
    (hi : vi.Holds p i') (hl : vl.Holds p l') :
    l ≤ (LPG.mk I' L' i' l' p.k).d ∧ (LPG.mk I' L' i' l' p.k).d ≤ h ∧ (LPG.mk I' L' i' l' p.k).d = p.d - dcut zi vi ∧
      dcut zi vi ≤ B.yl := by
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

/-- A callee's g: the caller's less c / k, in the callee's interval, and c / k is at most the box's low end. -/
theorem g_val {k : Nat} {zi : Bool} {vI vL : AVG} {B : Box} {p : LPG} {l h : Nat} {I' L' i' l' : W}
    (hk : p.k = k) (hok : gOk k zi vI vL B l h = true) (hB : InG B p) (hz : zi = true → p.I = 0)
    (hI : vI.Holds p I') (hL : vL.Holds p L') :
    l ≤ (LPG.mk I' L' i' l' p.k).g ∧ (LPG.mk I' L' i' l' p.k).g ≤ h ∧
      (LPG.mk I' L' i' l' p.k).g = p.g - gcut k zi vI ∧ gcut k zi vI ≤ B.xl := by
  subst hk
  unfold gOk at hok
  split at hok
  · rename_i c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨h0, hk0⟩, hdv⟩, h1⟩, h2⟩, h3⟩ := hok
    obtain rfl : L' = p.L := hL
    have hI' := goff_sound hc hI hz
    have key := cdiv_sub (x := p.L.toInt - I32 p.I) hk0 hdv
    have hm : 0 ≤ c / (p.k : Int) := Int.ediv_nonneg h0 (by omega)
    have g1 := hB.1
    have g2 := hB.2.1
    simp only [gcut, hc, Option.getD_some, LPG.g] at g1 g2 ⊢
    rw [show p.L.toInt - I32 I' = p.L.toInt - I32 p.I - c by omega, key]
    omega
  · cases hok

theorem fits_insideG {e : EntG} {gc dc a rx rd s : Nat} {B : Box} (hgc : gc ≤ B.xl) (hdc : dc ≤ B.yl)
    (c1 : fitsG e gc dc a rx rd s B.xl B.yl = true) (c2 : fitsG e gc dc a rx rd s B.xl B.yh = true)
    (c3 : fitsG e gc dc a rx rd s B.xh B.yl = true) (c4 : fitsG e gc dc a rx rd s B.xh B.yh = true)
    {X D : Nat} (hX1 : B.xl ≤ X) (hX2 : X ≤ B.xh) (hD1 : B.yl ≤ D) (hD2 : D ≤ B.yh) :
    s + e.a + e.rx * (X - gc) + e.rd * (D - dc) ≤ a + rx * X + rd * D := by
  have tg : ∀ X, B.xl ≤ X → e.rx * (X - gc) + e.rx * gc = e.rx * X := by
    intro X hX; rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have td : ∀ D, B.yl ≤ D → e.rd * (D - dc) + e.rd * dc = e.rd * D := by
    intro D hD; rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  simp only [fitsG, decide_eq_true_eq] at c1 c2 c3 c4
  have k1 := tg B.xl (Nat.le_refl _)
  have k3 := tg B.xh (by omega)
  have k0 := tg X hX1
  have d1 := td B.yl (Nat.le_refl _)
  have d2 := td B.yh (by omega)
  have d0 := td D hD1
  have := nbox (g := s + e.a) (u := e.rx) (v := e.rd) (f := a + e.rx * gc + e.rd * dc) (r := rx) (q := rd)
    (by omega) (by omega) (by omega) (by omega) hX1 hX2 hD1 hD2
  omega

theorem chkLet_cost {P : ParG} {a rx rd : Nat} {zi : Bool} {kont : List AVG → Box → Nat → Bool} {c : WCode} {ρA : List AVG}
    {B : Box} {s : Nat} {p : LPG} (h : chkLet P a rx rd zi kont c ρA B s = true) (hB : InG B p) :
    s + cost P.nt c ≤ a + rx * p.g + rd * p.d := by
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
    (h : chkG P a rx rd zi c ρA B s = true) (hB : InG B p) : s + cost P.nt c ≤ a + rx * p.g + rd * p.d := by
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
    ∃ k e, avG ws 0 = .con k ∧ P.T[k.toNat]? = some e ∧ ws.length = P.n ∧ ziOk zi e ws = true ∧
      gOk P.k zi (avG ws e.pI) (avG ws e.pL) B e.B.xl e.B.xh = true ∧ dOk zi (avG ws e.pi) (avG ws e.pl) B e.B.yl e.B.yh = true ∧
      fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yl = true ∧
      fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xl B.yh = true ∧
      fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yl = true ∧
      fitsG e (gcut P.k zi (avG ws e.pI)) (dcut zi (avG ws e.pi)) a rx rd s B.xh B.yh = true := by
  unfold callOkG at h
  split at h
  · rename_i k h0
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := h
      exact ⟨k, e, h0, he, g1, g2, g3, g4, g5, g6, g7, g8⟩
    · cases h
  · cases h

/-- The words of a call of the dispatcher are as `entryG` says, for the (I, L, i, l) of that call. -/
theorem entryG_holds {P : ParG} {e : EntG} {p : LPG} {k l : W} {ws : List W} (hn : ws.length = P.n)
    (h0 : ∀ w, ws[0]? = some w → w = k) (hI : ∀ w, ws[e.pI]? = some w → w = p.I)
    (hL : ∀ w, ws[e.pL]? = some w → w = p.L) (hi : ∀ w, ws[e.pi]? = some w → w = p.i)
    (hl : ∀ w, ws[e.pl]? = some w → w = p.l) (hz : e.zi = true → p.i = 0 ∧ p.I = 0) (hidx : l.toNat = P.idx) :
    List.Forall₂ (AVG.Holds p) (entryG P k.toNat e) (ws ++ [l]) := by
  refine List.rel_append ?_ (.cons ?_ .nil)
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [hn], fun i hi1 hi' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hw : ws[i]? = some ws[i] := List.getElem?_eq_getElem hi'
    split
    next h =>
      subst h
      show _ = BitVec.ofNat 64 k.toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact h0 _ hw
    next =>
      split
      next h =>
        subst h
        have e1 := hI _ hw
        split
        next hz1 =>
          show _ = (0 : W)
          rw [e1]; exact (hz hz1).2
        next =>
          show I32 _ = I32 p.I + 0
          rw [e1, Int.add_zero]
      next =>
        split
        next h =>
          subst h
          exact hL _ hw
        next =>
          split
          next h =>
            subst h
            have e1 := hi _ hw
            split
            next hz1 =>
              show _ = (0 : W)
              rw [e1]; exact (hz hz1).1
            next =>
              show _ = p.i.toInt + 0
              rw [e1, Int.add_zero]
          next =>
            split
            next h =>
              subst h
              exact hl _ hw
            next => trivial
  · show l = BitVec.ofNat 64 P.idx
    rw [← hidx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Runs -/

section
variable {tbl : Table}

/-- **chkLet_sound.** Inside a let-block whose continuation is right for runs of fewer than N steps, an accepted first part's
    runs of N steps cost what the claim allows. -/
theorem chkLet_sound {P : ParG} (hnt : tbl.length = P.nt) {a rx rd : Nat} {zi : Bool} {kont : List AVG → Box → Nat → Bool}
    {c₂ : WCode} {ρo : List W} {p : LPG} (hpk : p.k = P.k) :
    ∀ (N : Nat), (∀ n, n < N → ∀ (wsA : List AVG) (ws : List W) (B : Box) (s : Nat) (m : WMem) (W₁ : WSt × WMem),
        kont wsA B s = true → List.Forall₂ (AVG.Holds p) wsA ws → InG B p → WN tbl n (.run c₂ (ws ++ ρo) [], m) W₁ →
        ∃ t, s + t ≤ a + rx * p.g + rd * p.d ∧ WC tbl t (.run c₂ (ws ++ ρo) [], m) W₁) →
      ∀ {c : WCode} {ρA : List AVG} {ρ : List W} {B : Box} {s : Nat} {m : WMem} {W₁ : WSt × WMem},
      chkLet P a rx rd zi kont c ρA B s = true → List.Forall₂ (AVG.Holds p) ρA ρ → InG B p → (zi = true → p.i = 0 ∧ p.I = 0) →
      WN tbl N (.run c ρ [(c₂, ρo)], m) W₁ → ∃ t, s + t ≤ a + rx * p.g + rd * p.d ∧ WC tbl t (.run c ρ [(c₂, ρo)], m) W₁ := by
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
          · have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) (fun h => (hz h).1) hin hB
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
          have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) (fun h => (hz h).1) hin hB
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
              (.cons (mopG_sound hpk (evalAG_sound hρ _ he) hd ha) hρ) hB hz hr)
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
      chkG P a rx rd zi c ρA B s = true → List.Forall₂ (AVG.Holds p) ρA ρ → InG B p → (zi = true → p.i = 0 ∧ p.I = 0) → p.k = P.k →
      WN tbl N (.run c ρ [], m) W₁ → ∃ t, s + t ≤ a + rx * p.g + rd * p.d ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c ρA ρ p B s a rx rd zi m W₁ hc hρ hB hz hpk hr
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
            have := ih n (by omega) hc.2 (List.rel_append (evalAG_sound hρ o he) hρ) hB hz hpk hr
            rw [h7, Nat.add_assoc s 7]; exact this
          · exact glue hnt hs1 (ended rfl hr (by omega))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [stepW, Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        rw [h7]
        exact chkLet_sound (c₂ := c₂) (ρo := ρ) hnt hpk n
          (fun n' hn' wsA ws B' s' m' W' hkt hws hB' hr' => ih n' (by omega) hkt (List.rel_append hws hρ) hB' hz hpk hr')
          hc.2 hρ hB hz hr
    | load off i c =>
      simp only [chkG, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) (fun h => (hz h).1) hin hB
          exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial hρ) hB' hz hpk hr)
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
          have hB' := ldRef_sound (dl := P.dload) (holds_avG hρ (off + 1) hl) (holds_headG (evalAG_sound hρ i he)) (fun h => (hz h).1) hin hB
          exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial (.cons trivial hρ)) hB' hz hpk hr)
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
            exact glue hnt hs0 (ih n (by omega) hc.2 (.cons (mopG_sound hpk (evalAG_sound hρ _ he) hd ha) hρ) hB hz hpk hr)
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
          exact glue hnt hs0 (ih n (by omega) hc.1.2 hρ (refineG_sound (t := true) hw hB) hz hpk hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 hρ (refineG_sound (t := false) hw hB) hz hpk hr)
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
        obtain ⟨k, e, g0, ge, gn, gzz, gg, gd, c1, c2, c3, c4⟩ := callOkG_spec hcall
        obtain ⟨ne1, ne2⟩ := dOk_ne gd
        obtain ⟨ne3, ne4⟩ := gOk_ne gg
        have hpi := holds_getD hws e.pi ne1
        have hpl := holds_getD hws e.pl ne2
        have hpI := holds_getD hws e.pI ne3
        have hpL := holds_getD hws e.pL ne4
        obtain ⟨d1, d2, d3, d4⟩ := d_val (I' := ws[e.pI]?.getD 0) (L' := ws[e.pL]?.getD 0) gd hB (fun h => (hz h).1) hpi hpl
        obtain ⟨g1, g2, g3, g4⟩ := g_val (i' := ws[e.pi]?.getD 0) (l' := ws[e.pl]?.getD 0) hpk gg hB (fun h => (hz h).2) hpI hpL
        have hz' : e.zi = true → ws[e.pi]?.getD 0 = 0 ∧ ws[e.pI]?.getD 0 = 0 := fun h1 => by
          obtain ⟨z1, z2⟩ := ziOk_spec gzz h1
          exact ⟨isCon0_sound z1 hpi, isCon0_sound z2 hpI⟩
        have hent : List.Forall₂ (AVG.Holds ⟨ws[e.pI]?.getD 0, ws[e.pL]?.getD 0, ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, p.k⟩)
            (entryG P k.toNat e) (ws ++ [l]) :=
          entryG_holds (by rw [← hws.length_eq]; exact gn)
            (fun w hw => by have := holds_avG hws 0 hw; rw [g0] at this; exact this)
            (fun w hw => by simp only [hw, Option.getD_some]) (fun w hw => by simp only [hw, Option.getD_some])
            (fun w hw => by simp only [hw, Option.getD_some]) (fun w hw => by simp only [hw, Option.getD_some])
            hz' hidx
        have hB2 : InG e.B ⟨ws[e.pI]?.getD 0, ws[e.pL]?.getD 0, ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, p.k⟩ := ⟨g1, g2, d1, d2⟩
        obtain ⟨t, t1, t2⟩ := ih n (by omega) (hT _ e ge) hent hB2 hz' hpk hr
        have hin := fits_insideG g4 d4 c1 c2 c3 c4 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
        rw [g3, d3] at t1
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

/-- **cheap_labelG.** If the checker accepts every label, then from label k, with (g, d) in its box, every run costs at most
    a + rx * g + rd * d. -/
theorem cheap_labelG {P : ParG} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsG P body P.T 0 = true) {k : Nat} {e : EntG} (he : P.T[k]? = some e) {p : LPG} {ρ : List W}
    (hρ : List.Forall₂ (AVG.Holds p) (entryG P k e) ρ) (hB : InG e.B p) (hz : e.zi = true → p.i = 0 ∧ p.I = 0)
    (hpk : p.k = P.k) (m : WMem) :
    Cheap tbl (e.a + e.rx * p.g + e.rd * p.d) (.run body ρ [], m) := by
  have hT' : ∀ (k : Nat) (e : EntG), P.T[k]? = some e → chkG P e.a e.rx e.rd e.zi body (entryG P k e) e.B 0 = true :=
    fun k e he => by have := labelsG_spec hT k e he; rwa [Nat.zero_add] at this
  intro N W₁ hr
  obtain ⟨t, t1, t2⟩ := chkG_sound hnt hbody hT' N (hT' k e he) hρ hB hz hpk hr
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
  | .mop q os c, ρ, s => leadG P c (mopG P.k q (evalAG ρ (catOf os)) :: ρ) (s + cost P.nt (.mop q os c))
  | .app f x, ρ, s => some (s + cost P.nt (.app f x), evalAG ρ f, evalAG ρ x)
  | _, _, _ => none

/-- The main code's n₀ words, nothing known of them but that word lj is the length and word lL is the bound. -/
def mainG (n₀ lj lL : Nat) : List AVG :=
  (List.range n₀).map fun i => if i = lj then .len else if i = lL then .gl else .top

/-- The first label's bound word, as the main code passes it (F2): `gl` is the main code's word lL (`none`: read L there), a
    constant `con w` is w (`some w`: L is w); anything else is refused. -/
def boundG : AVG → Option (Option W)
  | .gl => some none
  | .con w => some (some w)
  | _ => none

theorem boundG_sound {p : LPG} {v : AVG} {Lw : Option W} {w : W} (h : boundG v = some Lw) (hv : v.Holds p w) :
    w = Lw.getD p.L := by
  cases v <;> simp only [boundG, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact hv
  · subst h; exact hv

/-- The price of the main code, its first label and that label's bound word (`boundG`). The main code passes 0 at both of the
    first label's index places (G-ZERO, D-ZERO), its word lL or a constant at the bound's place, and its word lj at the
    length's. -/
def startG (P : ParG) (main : WCode) (n₀ lj lL : Nat) : Option (Nat × Nat × Option W) :=
  match leadG P main (mainG n₀ lj lL) 0 with
  | some (s, f, ws) =>
    match avG f 0, avG ws 0 with
    | .con l, .con k =>
      match P.T[k.toNat]? with
      | some e =>
        match boundG (avG ws e.pL), avG ws e.pl with
        | some Lw, .len =>
          if l.toNat = P.idx ∧ ws.length = P.n ∧ isCon0 (avG ws e.pI) = true ∧ isCon0 (avG ws e.pi) = true then
            some (s, k.toNat, Lw) else none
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
    (hB : ∀ ws l m, l.toNat = P.idx → List.Forall₂ (AVG.Holds p) wsA ws → Cheap tbl B (.run body (ws ++ [l]) [], m))
    (hpk : p.k = P.k) :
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
            exact glue hnt hs0 (ih h (.cons (mopG_sound hpk (evalAG_sound hρ _ he) hd ha) hρ) hr)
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

/-- The main code's words are as `mainG` says, with the length its word lj, the bound its word lL and both indexes 0 (any k). -/
theorem mainG_holds {n₀ lj lL : Nat} {ρ₀ : List W} (hn : ρ₀.length = n₀) (k : Nat) :
    List.Forall₂ (AVG.Holds ⟨0, ρ₀[lL]?.getD 0, 0, ρ₀[lj]?.getD 0, k⟩) (mainG n₀ lj lL) ρ₀ := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [mainG, hn], fun i hi hi' => ?_⟩
  simp only [mainG, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  split
  next h =>
    show ρ₀[i] = ρ₀[lj]?.getD 0
    rw [← h, List.getElem?_eq_getElem hi', Option.getD_some]
  next =>
    split
    next h =>
      show ρ₀[i] = ρ₀[lL]?.getD 0
      rw [← h, List.getElem?_eq_getElem hi', Option.getD_some]
    next => trivial

/-- **cheap_mainG.** The bound for a whole program: the main code's price, and the claim of its first label at g = ⌈L.toInt / k⌉
    and d = the length word's toInt (both indexes 0), where L is the constant the main code passes at the bound's place
    (`Lw = some w`, F2) or else its word lL (`Lw = none`). -/
theorem cheap_mainG {P : ParG} (hnt : tbl.length = P.nt) {body main : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsG P body P.T 0 = true) {n₀ lj lL s k : Nat} {Lw : Option W}
    (hstart : startG P main n₀ lj lL = some (s, k, Lw)) {e : EntG}
    (he : P.T[k]? = some e) {ρ₀ : List W} (hn : ρ₀.length = n₀)
    (hB : InG e.B ⟨0, Lw.getD (ρ₀[lL]?.getD 0), 0, ρ₀[lj]?.getD 0, P.k⟩) (m : WMem) :
    Cheap tbl (s + (e.a + e.rx * (LPG.mk 0 (Lw.getD (ρ₀[lL]?.getD 0)) 0 (ρ₀[lj]?.getD 0) P.k).g +
      e.rd * (LPG.mk 0 (Lw.getD (ρ₀[lL]?.getD 0)) 0 (ρ₀[lj]?.getD 0) P.k).d)) (.run main ρ₀ [], m) := by
  unfold startG at hstart
  split at hstart
  · rename_i s' fA wsA hl
    split at hstart
    · rename_i l k' hf h0
      split at hstart
      · rename_i e' he'
        split at hstart
        · rename_i Lw' hp1 hp2
          split at hstart
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hstart
            obtain ⟨rfl, rfl, rfl⟩ := hstart
            have hee : e = e' := by rw [he] at he'; exact Option.some.inj he'
            subst hee
            intro N W₁ hr
            have hρ := mainG_holds (lj := lj) (lL := lL) hn P.k
            obtain ⟨t, t1, t2⟩ := leadG_sound hnt hbody (p := ⟨0, ρ₀[lL]?.getD 0, 0, ρ₀[lj]?.getD 0, P.k⟩)
              (B := e.a + e.rx * (LPG.mk 0 (Lw'.getD (ρ₀[lL]?.getD 0)) 0 (ρ₀[lj]?.getD 0) P.k).g +
                e.rd * (LPG.mk 0 (Lw'.getD (ρ₀[lL]?.getD 0)) 0 (ρ₀[lj]?.getD 0) P.k).d)
              (fun l₁ h => by have := holds_avG h 0 rfl; rw [hf] at this; rw [show l₁ = l from this]; exact hcond.1)
              (fun ws l₁ m hidx hws => cheap_labelG (p := ⟨0, Lw'.getD (ρ₀[lL]?.getD 0), 0, ρ₀[lj]?.getD 0, P.k⟩)
                hnt hbody hT he
                (entryG_holds (by rw [← hws.length_eq]; exact hcond.2.1)
                  (fun w hw => by have := holds_avG hws 0 hw; rw [h0] at this; exact this)
                  (fun w hw => by exact isCon0_sound hcond.2.2.1 (holds_avG hws e.pI hw))
                  (fun w hw => boundG_sound hp1 (holds_avG hws e.pL hw))
                  (fun w hw => by exact isCon0_sound hcond.2.2.2 (holds_avG hws e.pi hw))
                  (fun w hw => by have := holds_avG hws e.pl hw; rw [hp2] at this; exact this)
                  (fun _ => by exact ⟨rfl, rfl⟩) hidx) hB (fun _ => by exact ⟨rfl, rfl⟩) rfl m)
              rfl main hl hρ hr
            exact ⟨t, by omega, t2⟩
          · cases hstart
        · cases hstart
      · cases hstart
    · cases hstart
  · cases hstart

end

end Brownfield.NSG

#print axioms Brownfield.NSG.chkG_sound
#print axioms Brownfield.NSG.chkLet_sound
#print axioms Brownfield.NSG.cheap_labelG
#print axioms Brownfield.NSG.cheap_mainG
#print axioms Brownfield.NSG.mopG_sound
#print axioms Brownfield.NSG.g1_addNsw
#print axioms Brownfield.NSG.g2_sext
#print axioms Brownfield.NSG.g3_ofInt
#print axioms Brownfield.NSG.g4_slt
