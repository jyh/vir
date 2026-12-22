/-
  STATUS-vir row 1034, part (2) (PREDICTIONS-STEPS-Z-PACKED.md, Addendum 2): StepsCheckZK with a COUNT of NULs in place of one zero cell. WRITTEN BY A
  SCRIPT (probes/steps2/mk_zn.py) from StepsCheckZK.lean's text; the texts of chkZ, chkLetZ and their soundness proofs are
  unchanged; refineZ, zkB, modeI and modeII, which they call, are not. Not edited by hand.
-/
import Brownfield.StepsCheck2
import Brownfield.StepsCheckL
import Brownfield.ZeroCount

namespace Brownfield.NSZN
open VIRC S3 K7 Brownfield.NS Brownfield.NS2

/-! ## What is known of a word -/

/-- The tracked words: x, the src index, the src capability's length and base words, the dst capability's base and length words;
    the measure Z; and a ghost: f k says whether the cell at the index + k is a NUL (fixed at a label's entry; a store does not change it). -/
structure LP where
  x : W
  i : W
  l : W
  b : W
  db : W
  dl : W
  Z : Nat
  f : Nat → Bool

/-- The low byte of a word is 0, as the test reads it. -/
def Z8 (w : W) : Prop := BitVec.ofInt 8 w.toInt = 0

/-- The words that ZeroCount speaks of. -/
def LP.k (p : LP) : NSZK.LP := ⟨p.x, p.i, p.l, p.b, p.db, p.dl, p.Z⟩

/-- ZP: the Z cells from the index are in the src capability, at least x of them are NULs, f says which, and no dst cell is one of the Z. -/
def ZP (m : WMem) (p : LP) : Prop := ZN m p.k 0 ∧ ZF m p.k p.f

/-- StepsCheck2's box, and nz: the first nz cells from the index are known not to be NULs. -/
structure Box where
  xl : Nat
  xh : Nat
  yl : Nat
  yh : Nat
  nz : Nat

def Box.set (B : Box) : Bool → Nat → Nat → Box
  | true, l, h => ⟨B.xl, B.xh, l, h, B.nz⟩
  | false, l, h => ⟨l, h, B.yl, B.yh, B.nz⟩

def Box.empty (B : Box) : Bool := decide (B.xh < B.xl) || decide (B.yh < B.yl)

/-- A linear claim's least value on the box. -/
def low (a rx ry : Nat) (B : Box) : Nat := a + rx * B.xl + ry * B.yl

/-- (x, Z) is in the box, and the first nz cells are among the Z and are not NULs. -/
abbrev InZ (B : Box) (p : LP) : Prop :=
  B.xl ≤ p.x.toNat ∧ p.x.toNat ≤ B.xh ∧ B.yl ≤ p.Z ∧ p.Z ≤ B.yh ∧ ∀ k, k < B.nz → k < p.Z ∧ p.f k = false

/-- ZP and the box's known cells are ZeroCount's assumption. -/
theorem ZP.nz {m : WMem} {p : LP} {B : Box} (h : ZP m p) (hB : InZ B p) : ZN m p.k B.nz := by
  obtain ⟨⟨a0, a1, a2, -, a4⟩, hf⟩ := h
  exact ⟨a0, a1, a2, fun k hk => ⟨(hB.2.2.2.2 k hk).1, (hf k (hB.2.2.2.2 k hk).1).trans (hB.2.2.2.2 k hk).2⟩, a4⟩

/-- StepsCheckL's words, and: `base`, `dbase`, `dlen`: the src base, dst base and dst length words. `cz c`: the src cell at
    the index plus c (Z-LOAD): where c < Z, its low byte is 0 iff f c. `zw c`: a word whose low byte is not 0 unless it is 0, and where c < Z it is
    0 iff f c. `zt n c`: where c < Z, the truth value of n xor f c. -/
inductive AVZ
  | top
  | con (c : W)
  | lin (c : W)
  | rng (n : Bool) (a b : Nat)
  | idx (c : Int)
  | len
  | base
  | dbase
  | dlen
  | cz (c : Nat)
  | zw (c : Nat)
  | zt (n : Bool) (c : Nat)

def AVZ.Holds (p : LP) : AVZ → W → Prop
  | .top, _ => True
  | .con c, w => w = c
  | .lin c, w => w = p.x + c
  | .rng n a b, w => w = boolW (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b))
  | .idx c, w => w.toInt = p.i.toInt + c
  | .len, w => w = p.l
  | .base, w => w = p.b
  | .dbase, w => w = p.db
  | .dlen, w => w = p.dl
  | .cz c, w => c < p.Z → (Z8 w ↔ p.f c = true)
  | .zw c, w => (BitVec.setWidth 8 w = 0 → w = 0) ∧ (c < p.Z → (w = 0 ↔ p.f c = true))
  | .zt n c, w => c < p.Z → w = boolW (n ^^ p.f c)

def AVZ.isLen : AVZ → Bool
  | .len => true
  | _ => false

def AVZ.isBase : AVZ → Bool
  | .base => true
  | _ => false

def AVZ.isDbase : AVZ → Bool
  | .dbase => true
  | _ => false

def AVZ.isDlen : AVZ → Bool
  | .dlen => true
  | _ => false

def avZ (l : List AVZ) (i : Nat) : AVZ := l.getD i .top

def notZ : AVZ → AVZ
  | .con c => .con (1 - c)
  | .rng n a b => .rng (!n) a b
  | .zt n c => .zt (!n) c
  | _ => .top

/-- D-IDX: a checked add or subtraction of a constant to the index. -/
def arithZ : AOp → AVZ → AVZ → AVZ
  | .eq, .con a, .con b => .con (boolW (decide (a = b)))
  | .add, .idx c, .con d => .idx (c + d.toInt)
  | .add, .con d, .idx c => .idx (c + d.toInt)
  | .sub, .idx c, .con d => .idx (c - d.toInt)
  | _, _, _ => .top

def evalAZ (ρ : List AVZ) : WOpd → List AVZ
  | .slice off len => (ρ.drop off).take len
  | .imm ws => ws.map .con
  | .arith op a b => [arithZ op (avZ (evalAZ ρ a) 0) (avZ (evalAZ ρ b) 0)]
  | .bnot a => [notZ (avZ (evalAZ ρ a) 0)]
  | .cat a b => evalAZ ρ a ++ evalAZ ρ b
  | .take n a => (evalAZ ρ a).take n
  | .drop n a => (evalAZ ρ a).drop n
  | .tag t pad a => .con t :: evalAZ ρ a ++ List.replicate pad (.con 0)

/-- X-MOP and X-TEST as StepsCheckL's `mopL`; and Z-TEST's chain: `ofInt w8` of the cell c is 0 iff that cell is a NUL (where c < Z), so is
    its `sext p8_32`, and an equality of such a word with 0, at any width, is true iff it is one. Everything else is unknown. -/
def mopZ (xoff : Bool) : VIRL2.MOp → List AVZ → AVZ
  | .bin .add .w64, [.lin c, .con d] => .lin (c + d)
  | .bin .sub .w64, [.lin c, .con d] => .lin (c - d)
  | .ofInt .w64, [.con c] => .con c
  | .cmp .ule .w64, [.con a, .lin c] => if c = 0 then .rng false a.toNat (2 ^ 64) else .top
  | .cmp .ule .w64, [.lin c, .con a] => if c = 0 then .rng false 0 a.toNat else .top
  | .cmp .ult .w64, [.con a, .lin c] => if c = 0 then .rng false (a.toNat + 1) (2 ^ 64) else .top
  | .cmp .ult .w64, [.lin c, .con a] => if c = 0 then .rng true a.toNat (2 ^ 64) else .top
  | .cmp .eq .w64, [.lin c, .con a] => if xoff = true ∨ c = 0 then .rng false (a - c).toNat (a - c).toNat else .top
  | .cmp .eq .w64, [.con a, .lin c] => if xoff = true ∨ c = 0 then .rng false (a - c).toNat (a - c).toNat else .top
  | .ofInt .w8, [.cz c] => .zw c
  | .sext .p8_32, [.zw c] => .zw c
  | .cmp .eq _, [.zw c, .con d] => if d = 0 then .zt false c else .top
  | _, _ => .top

/-- The box where a test came out as t. Z-TEST (if `ztest`): where a `zt n c` test came out as n, the cell c is not a NUL; if it is
    the first that was not known, and one of the Z, one more is known. -/
def refineZ (ztest : Bool) (t : Bool) (v : AVZ) (B : Box) : Box :=
  match v with
  | .con c => if c = boolW t then B else B.set false 1 0
  | .rng n a b =>
    if (t ^^ n) = true then B.set false (max B.xl a) (min B.xh b)
    else if a ≤ B.xl then B.set false (max B.xl (b + 1)) B.xh
    else if B.xh ≤ b then B.set false B.xl (min B.xh (a - 1))
    else B
  | .zt n c => if ztest && (t == n) && (c == B.nz) && decide (c + 1 ≤ B.yl) then ⟨B.xl, B.xh, B.yl, B.yh, c + 1⟩ else B
  | _ => B

/-- Z-KNOWN (if `zknown`): where x ≤ zx on the whole box, ZP holds, so Z ≥ nz + x. -/
def zkB (zknown : Bool) (zx : Int) (B : Box) : Box :=
  if zknown && decide ((B.xh : Int) ≤ zx) then B.set true (max B.yl (B.nz + B.xl)) B.yh else B

/-- The index's offset: `idx c`; or (D-ZERO) a constant k, when the claim's index is 0. -/
def ioff (zi : Bool) : AVZ → Option Int
  | .idx c => some c
  | .con k => if zi = true then some k.toInt else none
  | _ => none

/-- Z-LOAD: a load whose base word is the claim's src base, whose length word is the claim's src length, at the index plus c ≥ 0,
    where x ≤ zx on the whole box and c = 0 or the box has Z ≥ c + 1, yields the cell c. -/
def ldZ (zi : Bool) (zx : Int) (vb vl vi : AVZ) (B : Box) : AVZ :=
  match vb, vl, ioff zi vi with
  | .base, .len, some c => if 0 ≤ c ∧ (c = 0 ∨ c.toNat + 1 ≤ B.yl) ∧ (B.xh : Int) ≤ zx then .cz c.toNat else .top
  | _, _, _ => .top

/-! ## The checker -/

/-- A label's claim: x is the argument's word px; the src index, length and base words are pi, pl, pb (no index word if zi: the
    index is 0); the dst base and length words are pdb, pdl; ZP is assumed where x ≤ zx; with (x, Z) in the box B, every run costs
    at most a + rx * x + rz * Z. -/
structure EntZ where
  px : Nat
  pi : Nat
  pl : Nat
  pb : Nat
  pdb : Nat
  pdl : Nat
  zi : Bool
  zx : Int
  a : Nat
  rx : Nat
  rz : Nat
  B : Box

/-- What does not change during a check: StepsCheck's four, and three arms that can be turned off (the controls). -/
structure ParZ where
  nt : Nat
  idx : Nat
  n : Nat
  T : List EntZ
  xoff : Bool
  ztest : Bool
  zknown : Bool

/-- A callee's x at the caller's x: the caller's x less (0 - c), or a constant. -/
def xval : AVZ → Nat → Nat
  | .lin c, X => X - (0 - c).toNat
  | .con w, _ => w.toNat
  | _, _ => 0

/-- X-CALL: on the caller's box, v lands in [l, h]. -/
def xOk (v : AVZ) (B : Box) (l h : Nat) : Bool :=
  match v with
  | .lin c => decide ((0 - c).toNat ≤ B.xl) && decide (l + (0 - c).toNat ≤ B.xl) && decide (B.xh ≤ h + (0 - c).toNat)
  | .con w => decide (l ≤ w.toNat) && decide (w.toNat ≤ h)
  | _ => false

/-- Z-CALL (i): wherever the callee (threshold ezx) assumes ZP, the caller (threshold zx) does. -/
def regionOk (v : AVZ) (B : Box) (zx ezx : Int) : Bool :=
  match v with
  | .lin c => decide (min (B.xh : Int) (ezx + ((0 - c).toNat : Int)) ≤ zx)
  | .con w => decide (ezx < (w.toNat : Int)) || decide ((B.xh : Int) ≤ zx)
  | _ => false

/-- Z-CALL (ii): the callee (threshold ezx) assumes ZP nowhere on the box. -/
def neverZ (v : AVZ) (B : Box) (ezx : Int) : Bool :=
  match v with
  | .lin c => decide (ezx + ((0 - c).toNat : Int) < (B.xl : Int))
  | .con w => decide (ezx < (w.toNat : Int))
  | _ => false

/-- Z-CALL (i): of the c cells that the callee is further, the known ones cost no string, each of the others one. -/
def dropOk (v : AVZ) (B : Box) (c : Nat) : Bool :=
  match v with
  | .lin d => decide (c - B.nz ≤ (0 - d).toNat)
  | .con w => decide (w.toNat + (c - B.nz) ≤ B.xl)
  | _ => false

/-- Z-CALL (i) at the caller's corner (X, Z): the callee's claim at Z - dc and the price so far fit in the caller's claim. -/
def fitsZ (e : EntZ) (vx : AVZ) (dc a rx rz s X Z : Nat) : Bool :=
  decide (s + e.a + e.rx * xval vx X + e.rz * (Z - dc) ≤ a + rx * X + rz * Z)

/-- Z-CALL (ii) at the caller's corner (X, Z): the callee's claim at its box's z low end and the price so far fit. -/
def fitsN (e : EntZ) (vx : AVZ) (a rx rz s X Z : Nat) : Bool :=
  decide (s + e.a + e.rx * xval vx X + e.rz * e.B.yl ≤ a + rx * X + rz * Z)

/-- Z-CALL (i): the callee's index is the caller's plus c, its src words are the caller's, and its dst words too unless its
    dst length position is past the call's words (no dst: its dst length is 0; row 1024, PRICE-STEPS-Z-K item 3), its Z (the caller's less c)
    lands in its box, wherever it assumes ZP so does the caller, and it fits at the four corners. -/
def modeI (e : EntZ) (zi : Bool) (zx : Int) (ws : List AVZ) (B : Box) (a rx rz s : Nat) : Bool :=
  match ioff zi (avZ ws e.pi) with
  | some c =>
    decide (0 ≤ c) && (decide (c.toNat ≤ B.yl) && dropOk (avZ ws e.px) B c.toNat && decide (e.B.nz ≤ B.nz - c.toNat)) && (avZ ws e.pl).isLen && (avZ ws e.pb).isBase &&
      (decide (ws.length ≤ e.pdl) || ((avZ ws e.pdb).isDbase && (avZ ws e.pdl).isDlen)) && decide (e.B.yl + c.toNat ≤ B.yl) &&
      decide (B.yh ≤ e.B.yh + c.toNat) && regionOk (avZ ws e.px) B zx e.zx &&
      fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xl B.yl && fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xl B.yh &&
      fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xh B.yl && fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xh B.yh
  | none => false

/-- Z-CALL (ii): the callee assumes ZP nowhere on the box, its Z is its box's z low end, and it fits at the four corners. -/
def modeII (e : EntZ) (ws : List AVZ) (B : Box) (a rx rz s : Nat) : Bool :=
  neverZ (avZ ws e.px) B e.zx && decide (e.B.yl ≤ e.B.yh ∧ e.B.nz ≤ e.B.yl) &&
    fitsN e (avZ ws e.px) a rx rz s B.xl B.yl && fitsN e (avZ ws e.px) a rx rz s B.xl B.yh &&
    fitsN e (avZ ws e.px) a rx rz s B.xh B.yl && fitsN e (avZ ws e.px) a rx rz s B.xh B.yh

/-- The dispatcher is called with label k, at the price s so far: k's claim has an index word, its x lands in its box, and
    Z-CALL (i) or (ii) holds. -/
def callOkZ (P : ParZ) (a rx rz : Nat) (zi : Bool) (zx : Int) (ws : List AVZ) (B : Box) (s : Nat) : Bool :=
  match avZ ws 0 with
  | .con k =>
    match P.T[k.toNat]? with
    | some e =>
      decide (ws.length = P.n) && !e.zi && xOk (avZ ws e.px) B e.B.xl e.B.xh &&
        (modeI e zi zx ws B a rx rz s || modeII e ws B a rx rz s)
    | none => false
  | _ => false

/-- A negative constant: a load at it faults. -/
def negIdxZ : AVZ → Bool
  | .con c => decide (c.toInt < 0)
  | _ => false

theorem negIdxZ_sound {p : LP} {v : AVZ} {w : W} (h : negIdxZ v = true) (hv : v.Holds p w) : w.toInt < 0 := by
  cases v <;> simp only [negIdxZ, Bool.false_eq_true, decide_eq_true_eq] at h
  simp only [AVZ.Holds] at hv
  rw [hv]; exact h

/-- A let-block's first part, as `chkZ`: its `ret` hands (the words, the box, the price) to `kont`; a load at a negative constant is a FAULT leaf
    (only its price is checked: the run ends there); a call is refused. -/
def chkLetZ (P : ParZ) (a rx rz : Nat) (zi : Bool) (zx : Int) (kont : List AVZ → Box → Nat → Bool) :
    WCode → List AVZ → Box → Nat → Bool
  | .ret o, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.ret o) ≤ low a rx rz B) && kont (evalAZ ρ o) B (s + cost P.nt (.ret o)))
  | .letE c₁ c₂, ρ, B, s => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx rz B) &&
        chkLetZ P a rx rz zi zx kont c₂ (evalAZ ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => false
  | .load off i c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx rz B) &&
      (negIdxZ (avZ (evalAZ ρ i) 0) ||
        chkLetZ P a rx rz zi zx kont c (ldZ zi zx (avZ ρ off) (avZ ρ (off + 1)) (avZ (evalAZ ρ i) 0) B :: ρ) B
          (s + cost P.nt (.load off i c))))
  | .store off i v c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx rz B) && (avZ ρ off).isDbase && (avZ ρ (off + 1)).isDlen &&
      chkLetZ P a rx rz zi zx kont c (.top :: .top :: ρ) B (s + cost P.nt (.store off i v c)))
  | .app _ _, _, B, _ => B.empty
  | .ite o c₁ c₂, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx rz B) &&
      chkLetZ P a rx rz zi zx kont c₁ ρ (zkB P.zknown zx (refineZ P.ztest true (avZ (evalAZ ρ o) 0) B)) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkLetZ P a rx rz zi zx kont c₂ ρ (zkB P.zknown zx (refineZ P.ztest false (avZ (evalAZ ρ o) 0) B)) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _, _, _, _ => false
  | .mop q os c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx rz B) &&
      chkLetZ P a rx rz zi zx kont c (mopZ P.xoff q (evalAZ ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))


/-- Every run of c, with the words ρ, (x, Z) in B, ZP where x ≤ zx and the price s so far, stays within a + rx * x + rz * Z. -/
def chkZ (P : ParZ) (a rx rz : Nat) (zi : Bool) (zx : Int) : WCode → List AVZ → Box → Nat → Bool
  | .ret o, _, B, s => B.empty || decide (s + cost P.nt (.ret o) ≤ low a rx rz B)
  | .letE c₁ c₂, ρ, B, s => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx rz B) &&
        chkZ P a rx rz zi zx c₂ (evalAZ ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => decide (s + 7 ≤ low a rx rz B) &&
        chkLetZ P a rx rz zi zx (fun ws B' s' => chkZ P a rx rz zi zx c₂ (ws ++ ρ) B' s') c₁ ρ B (s + 7)
  | .load off i c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx rz B) &&
      chkZ P a rx rz zi zx c (ldZ zi zx (avZ ρ off) (avZ ρ (off + 1)) (avZ (evalAZ ρ i) 0) B :: ρ) B
        (s + cost P.nt (.load off i c)))
  | .store off i v c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx rz B) && (avZ ρ off).isDbase && (avZ ρ (off + 1)).isDlen &&
      chkZ P a rx rz zi zx c (.top :: .top :: ρ) B (s + cost P.nt (.store off i v c)))
  | .app f x, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.app f x) ≤ low a rx rz B) &&
      (match avZ (evalAZ ρ f) 0 with
        | .con l => decide (l.toNat = P.idx)
        | _ => false) && callOkZ P a rx rz zi zx (evalAZ ρ x) B (s + cost P.nt (.app f x)))
  | .ite o c₁ c₂, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx rz B) &&
      chkZ P a rx rz zi zx c₁ ρ (zkB P.zknown zx (refineZ P.ztest true (avZ (evalAZ ρ o) 0) B)) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkZ P a rx rz zi zx c₂ ρ (zkB P.zknown zx (refineZ P.ztest false (avZ (evalAZ ρ o) 0) B)) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _, _, _, _ => false
  | .mop q os c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx rz B) &&
      chkZ P a rx rz zi zx c (mopZ P.xoff q (evalAZ ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))

/-- The dispatcher's words at label k: the label, x, the index (unless zi), the src length and base, the dst base and length at
    their places, nothing known of the others; then its own index. -/
def entryZ (P : ParZ) (k : Nat) (e : EntZ) : List AVZ :=
  (List.range P.n).map (fun i => if i = 0 then .con (BitVec.ofNat 64 k) else if i = e.px then .lin 0
    else if e.zi = false ∧ i = e.pi then .idx 0 else if i = e.pl then .len else if i = e.pb then .base
    else if i = e.pdb then .dbase else if i = e.pdl then .dlen else .top) ++ [.con (BitVec.ofNat 64 P.idx)]

/-- The checker accepts every label from k on; the box at a label's entry is its claim's box after Z-KNOWN. -/
def labelsZ (P : ParZ) (body : WCode) : List EntZ → Nat → Bool
  | [], _ => true
  | e :: es, k => chkZ P e.a e.rx e.rz e.zi e.zx body (entryZ P k e) (zkB P.zknown e.zx e.B) 0 && labelsZ P body es (k + 1)

/-- The labels from k on that the checker does not accept: the controls name them. -/
def refusedZ (P : ParZ) (body : WCode) : List EntZ → Nat → List Nat
  | [], _ => []
  | e :: es, k => (if chkZ P e.a e.rx e.rz e.zi e.zx body (entryZ P k e) (zkB P.zknown e.zx e.B) 0 then [] else [k]) ++
      refusedZ P body es (k + 1)

/-! ## The code before the first call -/

/-- Follow the main code to its call of the dispatcher: the price, the callee's word, the argument's words. No test and no store
    is allowed on the way; a load's word is unknown. -/
def leadZ (P : ParZ) : WCode → List AVZ → Nat → Option (Nat × List AVZ × List AVZ)
  | .letE c₁ c₂, ρ, s =>
    match c₁ with
    | .ret o => leadZ P c₂ (evalAZ ρ o ++ ρ) (s + (7 + cost P.nt (.ret o)))
    | _ => none
  | .load off i c, ρ, s => leadZ P c (.top :: ρ) (s + cost P.nt (.load off i c))
  | .mop q os c, ρ, s => leadZ P c (mopZ P.xoff q (evalAZ ρ (catOf os)) :: ρ) (s + cost P.nt (.mop q os c))
  | .app f x, ρ, s => some (s + cost P.nt (.app f x), evalAZ ρ f, evalAZ ρ x)
  | _, _, _ => none

/-- The main code's n₀ words: word lb is the src base, lj the src length, ldb the dst base, ldl the dst length; nothing known
    of the others. -/
def mainZ (n₀ lb lj ldb ldl : Nat) : List AVZ :=
  (List.range n₀).map fun i => if i = lb then .base else if i = lj then .len else if i = ldb then .dbase
    else if i = ldl then .dlen else .top

/-- The price of the main code, its first label and the first x. The first label's claim has no index word (D-ZERO), its x is
    a constant, and its src length, src base, dst base and dst length words are the main code's words lj, lb, ldb, ldl; or
    its dst positions are both past the call's words (no dst; row 1024, PREDICTIONS-STEPS-CARES-Z addendum 1). -/
def startZ (P : ParZ) (main : WCode) (n₀ lb lj ldb ldl : Nat) : Option (Nat × Nat × W) :=
  match leadZ P main (mainZ n₀ lb lj ldb ldl) 0 with
  | some (s, f, ws) =>
    match avZ f 0, avZ ws 0 with
    | .con l, .con k =>
      match P.T[k.toNat]? with
      | some e =>
        match avZ ws e.px with
        | .con w1 =>
          if l.toNat = P.idx ∧ ws.length = P.n ∧ e.zi = true ∧ (avZ ws e.pl).isLen = true ∧ (avZ ws e.pb).isBase = true ∧
              ((ws.length ≤ e.pdb ∧ ws.length ≤ e.pdl) ∨ ((avZ ws e.pdb).isDbase = true ∧ (avZ ws e.pdl).isDlen = true)) then
            some (s, k.toNat, w1) else none
        | _ => none
      | none => none
    | _, _ => none
  | none => none


/-! ## It is right: words, operations, tests, loads, stores -/

theorem AVZ.isLen_eq {v : AVZ} (h : v.isLen = true) : v = .len := by
  cases v <;> first | rfl | simp [AVZ.isLen] at h

theorem AVZ.isBase_eq {v : AVZ} (h : v.isBase = true) : v = .base := by
  cases v <;> first | rfl | simp [AVZ.isBase] at h

theorem AVZ.isDbase_eq {v : AVZ} (h : v.isDbase = true) : v = .dbase := by
  cases v <;> first | rfl | simp [AVZ.isDbase] at h

theorem AVZ.isDlen_eq {v : AVZ} (h : v.isDlen = true) : v = .dlen := by
  cases v <;> first | rfl | simp [AVZ.isDlen] at h

theorem holds_avZ {p : LP} {l : List AVZ} {ws : List W} (h : List.Forall₂ (AVZ.Holds p) l ws) (i : Nat) {w : W}
    (hw : ws[i]? = some w) : (avZ l i).Holds p w := by
  induction h generalizing i with
  | nil => simp at hw
  | cons h1 _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw; exact h1
    | succ i => exact ih i (by simpa using hw)

theorem holds_headZ {p : LP} {l : List AVZ} {w : W} (h : List.Forall₂ (AVZ.Holds p) l [w]) : (avZ l 0).Holds p w :=
  holds_avZ h 0 rfl

/-- A known abstract word has a word under it. -/
theorem holds_getDZ {p : LP} {l : List AVZ} {ws : List W} (h : List.Forall₂ (AVZ.Holds p) l ws) (i : Nat)
    (hnt : avZ l i ≠ .top) : (avZ l i).Holds p (ws[i]?.getD 0) := by
  cases hw : ws[i]? with
  | some w => exact holds_avZ h i hw
  | none =>
    have hlen := h.length_eq
    have hn : l[i]? = none := by rw [List.getElem?_eq_none_iff] at hw ⊢; omega
    exact absurd (by simp [avZ, List.getD_eq_getElem?_getD, hn]) hnt

/-- The same, for a word whose abstract value is named. -/
theorem holds_word {p : LP} {l : List AVZ} {ws : List W} (h : List.Forall₂ (AVZ.Holds p) l ws) {i : Nat} {v : AVZ}
    (hv : avZ l i = v) (hnt : v ≠ .top) : v.Holds p (ws[i]?.getD 0) := by
  subst hv; exact holds_getDZ h i hnt

theorem notZ_sound {p : LP} {w : W} {v : AVZ} (h : v.Holds p w) : (notZ v).Holds p (1 - w) := by
  cases v with
  | con c => obtain rfl : w = c := h; rfl
  | rng n a b =>
    have h' : w = boolW (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b)) := h
    subst h'
    show _ = boolW (!n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b))
    cases n <;> cases decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b) <;> rfl
  | zt n c =>
    have h' : c < p.Z → w = boolW (n ^^ p.f c) := h
    show c < p.Z → 1 - w = boolW (!n ^^ p.f c)
    intro hz
    rw [h' hz]
    cases n <;> cases p.f c <;> rfl
  | _ => trivial

theorem arithZ_sound {p : LP} {a b : W} {op : AOp} {u v : AVZ} {ws : List W} (hu : u.Holds p a) (hv : v.Holds p b)
    (h : op.apply a b = .ok ws) : ∃ w, ws = [w] ∧ (arithZ op u v).Holds p w := by
  have h1 : ∃ w, ws = [w] := by
    cases op <;> simp only [AOp.apply, VIRC.chk] at h <;> (try split at h) <;> simp only [WRes.ok.injEq, reduceCtorEq] at h <;> exact ⟨_, h.symm⟩
  obtain ⟨w, rfl⟩ := h1
  refine ⟨w, rfl, ?_⟩
  unfold arithZ
  split
  · obtain rfl : a = _ := hu
    obtain rfl : b = _ := hv
    simp only [AOp.apply, WRes.ok.injEq, List.cons.injEq, and_true] at h
    exact h.symm
  · rename_i c d
    have ha : a.toInt = p.i.toInt + c := hu
    obtain rfl : b = d := hv
    obtain ⟨h1, h2⟩ := NSL.chk_ok (show VIRC.chk (a.toInt + b.toInt) = .ok [w] from h)
    simp only [List.cons.injEq, and_true] at h1
    show w.toInt = p.i.toInt + (c + b.toInt)
    rw [h1, h2, ha, Int.add_assoc]
  · rename_i d c
    obtain rfl : a = d := hu
    have hb : b.toInt = p.i.toInt + c := hv
    obtain ⟨h1, h2⟩ := NSL.chk_ok (show VIRC.chk (a.toInt + b.toInt) = .ok [w] from h)
    simp only [List.cons.injEq, and_true] at h1
    show w.toInt = p.i.toInt + (c + a.toInt)
    rw [h1, h2, hb]; omega
  · rename_i c d
    have ha : a.toInt = p.i.toInt + c := hu
    obtain rfl : b = d := hv
    obtain ⟨h1, h2⟩ := NSL.chk_ok (show VIRC.chk (a.toInt - b.toInt) = .ok [w] from h)
    simp only [List.cons.injEq, and_true] at h1
    show w.toInt = p.i.toInt + (c - b.toInt)
    rw [h1, h2, ha]; omega
  · trivial

/-- **evalAZ_sound.** Where an operand has a value, its words are as the abstract ones say. -/
theorem evalAZ_sound {p : LP} {ρA : List AVZ} {ρ : List W} (h : List.Forall₂ (AVZ.Holds p) ρA ρ) :
    ∀ (o : WOpd) {ws : List W}, evalW ρ o = .ok ws → List.Forall₂ (AVZ.Holds p) (evalAZ ρA o) ws
  | .slice off len, ws, he => by
    simp only [evalW] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact List.forall₂_take _ (List.forall₂_drop _ h)
    · cases he
  | .imm us, ws, he => by
    simp only [evalW, WRes.ok.injEq] at he; subst he
    simp only [evalAZ]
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
      obtain ⟨w, rfl, hw⟩ := arithZ_sound (holds_headZ (evalAZ_sound h a ha)) (holds_headZ (evalAZ_sound h b hb)) he
      exact .cons hw .nil
    · cases he
  | .bnot a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    split at he
    · simp only [WRes.ok.injEq] at he; subst he
      exact .cons (notZ_sound (holds_headZ (evalAZ_sound h a ha))) .nil
    · cases he
  | .cat a b, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    cases hb : evalW ρ b <;> simp only [hb, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.rel_append (evalAZ_sound h a ha) (evalAZ_sound h b hb)
  | .take n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_take _ (evalAZ_sound h a ha)
  | .drop n a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    exact List.forall₂_drop _ (evalAZ_sound h a ha)
  | .tag t pad a, ws, he => by
    simp only [evalW] at he
    cases ha : evalW ρ a <;> simp only [ha, WRes.bind, reduceCtorEq] at he
    simp only [WRes.ok.injEq] at he; subst he
    refine List.rel_append (R := AVZ.Holds p) (.cons (show (AVZ.con t).Holds p t from rfl) (evalAZ_sound h a ha)) ?_
    induction pad with
    | zero => exact .nil
    | succ n ih => exact .cons rfl ih

theorem rng_holdsZ {p : LP} {n b : Bool} {a c : Nat} (h : b = (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ c))) :
    (AVZ.rng n a c).Holds p (boolW b) :=
  congrArg boolW h

theorem w8_zero (b : BitVec 8) : BitVec.setWidth 64 b = 0 ↔ b = 0 := by
  constructor
  · intro h
    have := congrArg (BitVec.setWidth 8) h
    simpa using this
  · rintro rfl; rfl

theorem zw_of8 (b : BitVec 8) : BitVec.setWidth 8 (BitVec.setWidth 64 b) = 0 → BitVec.setWidth 64 b = 0 := by
  intro h
  rw [w8_zero]
  simpa using h

theorem sx_zero (b : BitVec 8) : BitVec.setWidth 64 (BitVec.signExtend 32 b) = 0 ↔ b = 0 := by
  revert b; decide +kernel

theorem sx_of8 (b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.signExtend 32 b)) = 0 → BitVec.setWidth 64 (BitVec.signExtend 32 b) = 0 := by
  revert b; decide +kernel

/-- An equality with 0 at a width: a word whose low byte is not 0 unless it is 0 is 0 at every width iff it is 0. -/
theorem eq_width {w : VIRL2.Width} {y : W} (h : BitVec.setWidth 8 y = 0 → y = 0) :
    VIRL2.Cmp.ap .eq (BitVec.setWidth w.n y) (BitVec.setWidth w.n (0 : W)) = decide (y = 0) := by
  show decide (_ = _) = _
  rw [decide_eq_decide]
  constructor
  · intro h1
    apply h
    have h2 := congrArg (BitVec.setWidth 8) h1
    have h8 : 8 ≤ w.n := by cases w <;> decide
    rw [BitVec.setWidth_setWidth_of_le _ h8, BitVec.setWidth_setWidth_of_le _ h8] at h2
    exact h2
  · rintro rfl; rfl

/-- **mopZ_sound.** An operation's answer is as the abstract one says. -/
theorem mopZ_sound {p : LP} {xoff : Bool} {q : VIRL2.MOp} {vs : List AVZ} {xs : List W} {cs : List VIRL2.Const}
    {r : VIRL2.Const} (h : List.Forall₂ (AVZ.Holds p) vs xs) (hd : decWL q.args xs = some cs) (hr : q.apply cs = some r) :
    (mopZ xoff q vs).Holds p (encW r) := by
  have two : ∀ {u v : AVZ}, vs = [u, v] → q.args = [.bits .w64, .bits .w64] →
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
  have twoW : ∀ {u v : AVZ} {w : VIRL2.Width}, vs = [u, v] → q.args = [.bits w, .bits w] →
      ∃ y z : W, u.Holds p y ∧ v.Holds p z ∧ cs = [.bits w (y.setWidth w.n), .bits w (z.setWidth w.n)] := by
    rintro u v w rfl hq
    rw [hq] at hd
    cases h with
    | cons h1 h => cases h with
      | cons h2 h => cases h with
        | nil =>
          obtain ⟨y, z, he, rfl⟩ := decWL_bin hd
          simp only [List.cons.injEq, and_true] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨_, _, h1, h2, rfl⟩
  have one : ∀ {u : AVZ} {w : VIRL2.Width}, vs = [u] → q.args = [.bits w] →
      ∃ y : W, u.Holds p y ∧ cs = [.bits w (y.setWidth w.n)] := by
    rintro u w rfl hq
    rw [hq] at hd
    cases h with
    | cons h1 h => cases h with
      | nil =>
        obtain ⟨y, he, rfl⟩ := decWL_un hd
        simp only [List.cons.injEq, and_true] at he
        subst he
        exact ⟨_, h1, rfl⟩
  have hc0 : ∀ {c y : W}, c = 0 → (AVZ.lin c).Holds p y → y = p.x := by
    rintro c y rfl hy; exact (show y = p.x + 0 from hy).trans (BitVec.add_zero _)
  unfold mopZ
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
      refine rng_holdsZ ?_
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
      refine rng_holdsZ ?_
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
      refine rng_holdsZ ?_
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
      refine rng_holdsZ ?_
      show BitVec.ult (p.x : W) (z : W) = _
      rw [BitVec.ult_eq_decide, Bool.true_xor, ← decide_not, decide_eq_decide]; omega
    · trivial
  · split
    · rename_i c a hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : z = a := h2
      obtain rfl : y = p.x + c := h1
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 _ _).symm.trans hr)
      refine rng_holdsZ ?_
      show decide ((p.x + c : W) = (z : W)) = _
      rw [Bool.false_xor, decide_eq_decide]
      exact NSL.eq_off _ _ _
    · trivial
  · split
    · rename_i a c hc
      obtain ⟨y, z, h1, h2, rfl⟩ := two rfl rfl
      obtain rfl : y = a := h1
      obtain rfl : z = p.x + c := h2
      obtain rfl := Option.some.inj ((apply_cmp .eq .w64 _ _).symm.trans hr)
      refine rng_holdsZ ?_
      show decide ((y : W) = (p.x + c : W)) = _
      rw [Bool.false_xor, decide_eq_decide, eq_comm]
      exact NSL.eq_off _ _ _
    · trivial
  · -- Z-TEST, 1: `ofInt w8` of a cell
    cases h with
    | cons h1 h => cases h with
      | nil =>
        rename_i y
        have h1' : _ < p.Z → (Z8 y ↔ p.f _ = true) := h1
        simp only [VIRL2.MOp.args, decWL, decW, Option.bind_some, Option.map_some, Option.some.injEq] at hd
        subst hd
        obtain rfl := Option.some.inj hr
        exact ⟨zw_of8 _, fun hz => (w8_zero _).trans (h1' hz)⟩
  · -- Z-TEST, 2: `sext p8_32` of such a word
    obtain ⟨y, h1, rfl⟩ := one rfl rfl
    have h1' : (BitVec.setWidth 8 y = 0 → y = 0) ∧ (_ < p.Z → (y = 0 ↔ p.f _ = true)) := h1
    obtain rfl := Option.some.inj ((apply_sext .p8_32 _).symm.trans hr)
    exact ⟨sx_of8 _, fun hz => ((sx_zero _).trans ⟨h1'.1, fun h => by rw [h]; rfl⟩).trans (h1'.2 hz)⟩
  · -- Z-TEST, 3: its equality with 0, at any width
    split
    next hc =>
      obtain ⟨y, z, h1, h2, rfl⟩ := twoW rfl rfl
      have h1' : (BitVec.setWidth 8 y = 0 → y = 0) ∧ (_ < p.Z → (y = 0 ↔ p.f _ = true)) := h1
      have hz0 : z = 0 := (show z = _ from h2).trans hc
      subst hz0
      obtain rfl := Option.some.inj ((apply_cmp .eq _ _ _).symm.trans hr)
      show _ < p.Z → boolW (VIRL2.Cmp.ap .eq _ _) = boolW (false ^^ p.f _)
      intro hz
      rw [eq_width h1'.1, Bool.false_xor]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact h1'.2 hz
    next => trivial
  · trivial

theorem InZ.setx {B : Box} {p : LP} {l h : Nat} (hB : InZ B p) (h1 : l ≤ p.x.toNat) (h2 : p.x.toNat ≤ h) :
    InZ (B.set false l h) p :=
  ⟨h1, h2, hB.2.2.1, hB.2.2.2⟩

theorem InZ.setz {B : Box} {p : LP} {l h : Nat} (hB : InZ B p) (h1 : l ≤ p.Z) (h2 : p.Z ≤ h) : InZ (B.set true l h) p :=
  ⟨hB.1, hB.2.1, h1, h2, hB.2.2.2.2⟩

theorem InZ.not_empty {B : Box} {p : LP} (h : InZ B p) : B.empty = false := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have a1 : ¬ B.xh < B.xl := by omega
  have a2 : ¬ B.yh < B.yl := by omega
  simp only [Box.empty, a1, a2, decide_false, Bool.or_false]

theorem low_leZ {a rx rz : Nat} {B : Box} {p : LP} (h : InZ B p) : low a rx rz B ≤ a + rx * p.x.toNat + rz * p.Z := by
  obtain ⟨h1, -, h3, -⟩ := h
  have := Nat.mul_le_mul_left rx h1
  have := Nat.mul_le_mul_left rz h3
  unfold low; omega

/-- Where a test came out as t, (x, Z) is in the smaller box. -/
theorem refineZ_sound {p : LP} {ztest t : Bool} {v : AVZ} {B : Box} (h : v.Holds p (boolW t)) (hB : InZ B p) :
    InZ (refineZ ztest t v B) p := by
  cases v with
  | con c =>
    have hc : c = boolW t := (show boolW t = c from h).symm
    simp only [refineZ, if_pos hc]; exact hB
  | rng n a b =>
    have hp : (t ^^ n) = decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b) := by
      have := boolW_inj (show boolW t = boolW (n ^^ decide (a ≤ p.x.toNat ∧ p.x.toNat ≤ b)) from h)
      rw [this]; cases n <;> simp
    have g1 := hB.1
    have g2 := hB.2.1
    simp only [refineZ]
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
  | zt n c =>
    have h1 : c < p.Z → boolW t = boolW (n ^^ p.f c) := h
    simp only [refineZ]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨-, htn⟩, hcn⟩, hcy⟩ := hc
      have hcZ : c < p.Z := by have := hB.2.2.1; omega
      have hf : p.f c = false := by
        have h3 := boolW_inj (h1 hcZ)
        rw [htn] at h3
        revert h3
        cases n <;> cases p.f c <;> simp
      refine ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k B.nz with hk1 | hk1
      · exact hB.2.2.2.2 k hk1
      · obtain rfl : k = c := by have : k < c + 1 := hk; omega
        exact ⟨hcZ, hf⟩
    · exact hB
  | _ => exact hB

/-- Z-KNOWN is right: where x ≤ zx on the whole box, ZP gives Z ≥ nz + x. -/
theorem zkB_sound {zknown : Bool} {zx : Int} {B : Box} {p : LP} {m : WMem} (hB : InZ B p)
    (hZ : (p.x.toNat : Int) ≤ zx → ZP m p) : InZ (zkB zknown zx B) p := by
  unfold zkB
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have g2 := hB.2.1
    have g3 := hB.2.2.1
    have h1 : B.nz + p.x.toNat ≤ p.Z := ((hZ (by omega)).nz hB).le
    have g1 := hB.1
    exact hB.setz (by omega) hB.2.2.2.1
  · exact hB

theorem ioff_sound {p : LP} {zi : Bool} {v : AVZ} {w : W} {c : Int} (h : ioff zi v = some c) (hv : v.Holds p w)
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

/-- Z-LOAD is right: the loaded word, at the src base and the index plus c, is the cell c. -/
theorem ldZ_sound {p : LP} {m : WMem} {zi : Bool} {zx : Int} {vb vl vi : AVZ} {B : Box} {bw iw : W}
    (hb : vb.Holds p bw) (hi : vi.Holds p iw) (hz : zi = true → p.i = 0) (hB : InZ B p)
    (hZ : (p.x.toNat : Int) ≤ zx → ZP m p) : (ldZ zi zx vb vl vi B).Holds p (m (cellAddr bw iw)) := by
  unfold ldZ
  split
  · rename_i c hc
    split
    · rename_i h0
      obtain ⟨hc0, hcz, hxz⟩ := h0
      have hbw : bw = p.b := hb
      subst hbw
      have hi' := ioff_sound hc hi hz
      have g2 := hB.2.1
      have hzp := hZ (by omega)
      show c.toNat < p.Z → (Z8 (m (cellAddr p.b iw)) ↔ p.f c.toNat = true)
      intro hz2
      have hct : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg hc0
      have hcell : BitVec.ofInt 64 (p.i.toInt + ((c.toNat : Nat) : Int)) = iw := by
        rw [hct, ← hi', BitVec.ofInt_toInt]
      have h8 : nul m p.k c.toNat = p.f c.toNat := hzp.2 c.toNat hz2
      rw [← h8]
      unfold nul Z8
      rw [decide_eq_true_eq]
      show _ ↔ BitVec.ofInt 8 (m (cellAddr p.b (BitVec.ofInt 64 (p.i.toInt + ((c.toNat : Nat) : Int))))).toInt = 0
      rw [hcell]
    · trivial
  · trivial

/-- Z-STORE is right: a store into the dst capability leaves ZP. -/
theorem ZP_store {m : WMem} {p : LP} {j x : W} (h : ZP m p) (h1 : 0 ≤ j.toInt) (h2 : j.toInt < p.dl.toInt) :
    ZP (Function.update m (cellAddr p.db j) x) p :=
  ⟨ZN.store (p := p.k) h.1 h1 h2, ZF.store (p := p.k) h.2 h.1 h1 h2⟩

/-- The callee's assumption, c cells further, when its dst words are the caller's, or it has none (its dst length 0). -/
theorem ZP_call {m : WMem} {p q : LP} {B : Box} {c : Nat} (h : ZP m p) (hB : InZ B p) (hb : q.b = p.b) (hl : q.l = p.l)
    (hd : q.dl = 0 ∨ (q.db = p.db ∧ q.dl = p.dl)) (hi : q.i.toInt = p.i.toInt + (c : Int)) (hZ : q.Z + c = p.Z)
    (hx : q.x.toNat + (c - B.nz) ≤ p.x.toNat) (hf : ∀ k, q.f k = p.f (k + c)) : ZP m q := by
  have hn := h.nz hB
  constructor
  · rcases hd with h0 | ⟨hdb, hdl⟩
    · have hn' : ZN m (⟨p.x, p.i, p.l, p.b, q.db, q.dl, p.Z⟩ : NSZK.LP) B.nz := by
        obtain ⟨a0, a1, a2, a3, -⟩ := hn
        refine ⟨a0, a1, a2, a3, fun k _ j hj1 hj2 => ?_⟩
        have hj3 : j.toInt < q.dl.toInt := hj2
        rw [h0, show (0 : W).toInt = 0 by decide] at hj3
        omega
      exact (ZN.steps c (q := q.k) hn' hb hl rfl rfl hi hZ hx).weaken (Nat.zero_le _) rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
    · exact (ZN.steps c (q := q.k) hn hb hl hdb hdl hi hZ hx).weaken (Nat.zero_le _) rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
  · intro k hk
    have hk' : k < q.Z := hk
    have h2 : nul m p.k (k + c) = p.f (k + c) := h.2 (k + c) (show k + c < p.Z by omega)
    rw [hf k, ← h2]
    unfold nul
    show decide (BitVec.ofInt 8 (m (cellAddr q.b (BitVec.ofInt 64 (q.i.toInt + (k : Int))))).toInt = 0) =
      decide (BitVec.ofInt 8 (m (cellAddr p.b (BitVec.ofInt 64 (p.i.toInt + ((k + c : Nat) : Int))))).toInt = 0)
    rw [hb, hi, show p.i.toInt + (c : Int) + (k : Int) = p.i.toInt + ((k + c : Nat) : Int) by omega]

/-- Z-CALL (i)'s strings: the callee's x and the cells that were not known fit in the caller's x. -/
theorem dropOk_sound {v : AVZ} {B : Box} {c l h X : Nat} (hx : xOk v B l h = true) (hd : dropOk v B c = true) (hX : B.xl ≤ X) :
    xval v X + (c - B.nz) ≤ X := by
  cases v <;> simp only [xOk, dropOk, xval, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx hd ⊢ <;> omega

/-! ## Calls: the four corners decide -/

/-- A callee's x: the word in the call at its place (if any) is x', x' is in the callee's interval, and its price is xval's. -/
theorem x_val {e : EntZ} {v : AVZ} {B : Box} {p : LP} {ws : List W} {pos : Nat}
    (hok : xOk v B e.B.xl e.B.xh = true) (hB : InZ B p) (hv : ∀ w, ws[pos]? = some w → v.Holds p w) :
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

/-- On the box, a callee's x times its rate is linear in x, once a constant δ is added. -/
theorem x_lin {e : EntZ} {vx : AVZ} {B : Box} (hx : xOk vx B e.B.xl e.B.xh = true) :
    ∃ κ μ δ : Nat, ∀ X, B.xl ≤ X → e.rx * xval vx X + δ = κ + μ * X := by
  cases vx with
  | lin c =>
    simp only [xOk, Bool.and_eq_true, decide_eq_true_eq] at hx
    refine ⟨0, e.rx, e.rx * (0 - c).toNat, fun X hX => ?_⟩
    have : (0 - c).toNat ≤ X := by omega
    simp only [xval]
    rw [← Nat.mul_add, Nat.sub_add_cancel this]; omega
  | con w => exact ⟨e.rx * w.toNat, 0, 0, fun X _ => by simp [xval]⟩
  | _ => simp [xOk] at hx

theorem fits_insideI {e : EntZ} {vx : AVZ} {dc a rx rz s : Nat} {B : Box}
    (hx : xOk vx B e.B.xl e.B.xh = true) (hdc : dc ≤ B.yl)
    (c1 : fitsZ e vx dc a rx rz s B.xl B.yl = true) (c2 : fitsZ e vx dc a rx rz s B.xl B.yh = true)
    (c3 : fitsZ e vx dc a rx rz s B.xh B.yl = true) (c4 : fitsZ e vx dc a rx rz s B.xh B.yh = true)
    {X D : Nat} (hX1 : B.xl ≤ X) (hX2 : X ≤ B.xh) (hD1 : B.yl ≤ D) (hD2 : D ≤ B.yh) :
    s + e.a + e.rx * xval vx X + e.rz * (D - dc) ≤ a + rx * X + rz * D := by
  obtain ⟨κ, μ, δ, f1⟩ := x_lin hx
  have td : ∀ D, B.yl ≤ D → e.rz * (D - dc) + e.rz * dc = e.rz * D := by
    intro D hD; rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  simp only [fitsZ, decide_eq_true_eq] at c1 c2 c3 c4
  have k1 := f1 B.xl (Nat.le_refl _)
  have k3 := f1 B.xh (by omega)
  have k0 := f1 X hX1
  have d1 := td B.yl (Nat.le_refl _)
  have d2 := td B.yh (by omega)
  have d0 := td D hD1
  have := nbox (g := s + e.a + κ) (u := μ) (v := e.rz) (f := a + δ + e.rz * dc) (r := rx) (q := rz)
    (by omega) (by omega) (by omega) (by omega) hX1 hX2 hD1 hD2
  omega

theorem fits_insideII {e : EntZ} {vx : AVZ} {a rx rz s : Nat} {B : Box}
    (hx : xOk vx B e.B.xl e.B.xh = true)
    (c1 : fitsN e vx a rx rz s B.xl B.yl = true) (c2 : fitsN e vx a rx rz s B.xl B.yh = true)
    (c3 : fitsN e vx a rx rz s B.xh B.yl = true) (c4 : fitsN e vx a rx rz s B.xh B.yh = true)
    {X D : Nat} (hX1 : B.xl ≤ X) (hX2 : X ≤ B.xh) (hD1 : B.yl ≤ D) (hD2 : D ≤ B.yh) :
    s + e.a + e.rx * xval vx X + e.rz * e.B.yl ≤ a + rx * X + rz * D := by
  obtain ⟨κ, μ, δ, f1⟩ := x_lin hx
  simp only [fitsN, decide_eq_true_eq] at c1 c2 c3 c4
  have k1 := f1 B.xl (Nat.le_refl _)
  have k3 := f1 B.xh (by omega)
  have k0 := f1 X hX1
  have := nbox (g := s + e.a + κ + e.rz * e.B.yl) (u := μ) (v := 0) (f := a + δ) (r := rx) (q := rz)
    (by omega) (by omega) (by omega) (by omega) hX1 hX2 hD1 hD2
  omega

/-- Z-CALL (i)'s REGION: where the callee's x is at most its threshold, the caller's is at most its own. -/
theorem regionOk_sound {v : AVZ} {B : Box} {zx ezx : Int} (hok : regionOk v B zx ezx = true) {X : Nat} (hX : X ≤ B.xh)
    (h : (xval v X : Int) ≤ ezx) : (X : Int) ≤ zx := by
  cases v with
  | lin c =>
    simp only [regionOk, decide_eq_true_eq] at hok
    simp only [xval] at h
    omega
  | con w =>
    simp only [regionOk, Bool.or_eq_true, decide_eq_true_eq] at hok
    simp only [xval] at h
    omega
  | _ => simp [regionOk] at hok

/-- Z-CALL (ii)'s NEVER: the callee's x is above its threshold. -/
theorem neverZ_sound {v : AVZ} {B : Box} {ezx : Int} (hok : neverZ v B ezx = true) {X : Nat} (hX : B.xl ≤ X) :
    ezx < (xval v X : Int) := by
  cases v with
  | lin c =>
    simp only [neverZ, decide_eq_true_eq] at hok
    simp only [xval]
    omega
  | con w =>
    simp only [neverZ, decide_eq_true_eq] at hok
    simp only [xval]
    exact hok
  | _ => simp [neverZ] at hok

theorem chkLetZ_cost {P : ParZ} {a rx rz : Nat} {zi : Bool} {zx : Int} {kont : List AVZ → Box → Nat → Bool}
    {c : WCode} {ρA : List AVZ} {B : Box} {s : Nat}
    {p : LP} (h : chkLetZ P a rx rz zi zx kont c ρA B s = true) (hB : InZ B p) : s + cost P.nt c ≤ a + rx * p.x.toNat + rz * p.Z := by
  have hx := low_leZ (a := a) (rx := rx) (rz := rz) hB
  have hn := InZ.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkLetZ] at h
  | app _ _ => simp [chkLetZ, hn] at h
  | letE c₁ c₂ =>
    cases c₁ <;> simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | _ =>
    simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem chkZ_cost {P : ParZ} {a rx rz : Nat} {zi : Bool} {zx : Int} {c : WCode} {ρA : List AVZ} {B : Box} {s : Nat}
    {p : LP} (h : chkZ P a rx rz zi zx c ρA B s = true) (hB : InZ B p) : s + cost P.nt c ≤ a + rx * p.x.toNat + rz * p.Z := by
  have hx := low_leZ (a := a) (rx := rx) (rz := rz) hB
  have hn := InZ.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkZ] at h
  | letE c₁ c₂ =>
    have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl
    rw [h7]
    cases c₁ <;> simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega
  | _ =>
    simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem callOkZ_spec {P : ParZ} {a rx rz : Nat} {zi : Bool} {zx : Int} {ws : List AVZ} {B : Box} {s : Nat}
    (h : callOkZ P a rx rz zi zx ws B s = true) :
    ∃ k e, avZ ws 0 = .con k ∧ P.T[k.toNat]? = some e ∧ ws.length = P.n ∧ e.zi = false ∧
      xOk (avZ ws e.px) B e.B.xl e.B.xh = true ∧
      (modeI e zi zx ws B a rx rz s = true ∨ modeII e ws B a rx rz s = true) := by
  unfold callOkZ at h
  split at h
  · rename_i k h0
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, and_assoc] at h
      obtain ⟨g1, g2, g3, g4⟩ := h
      exact ⟨k, e, h0, he, g1, g2, g3, g4⟩
    · cases h
  · cases h

theorem modeI_spec {e : EntZ} {zi : Bool} {zx : Int} {ws : List AVZ} {B : Box} {a rx rz s : Nat}
    (h : modeI e zi zx ws B a rx rz s = true) :
    ∃ c, ioff zi (avZ ws e.pi) = some c ∧ 0 ≤ c ∧ (c.toNat ≤ B.yl ∧ dropOk (avZ ws e.px) B c.toNat = true ∧ e.B.nz ≤ B.nz - c.toNat) ∧ avZ ws e.pl = .len ∧ avZ ws e.pb = .base ∧
      (ws.length ≤ e.pdl ∨ (avZ ws e.pdb = .dbase ∧ avZ ws e.pdl = .dlen)) ∧ e.B.yl + c.toNat ≤ B.yl ∧ B.yh ≤ e.B.yh + c.toNat ∧
      regionOk (avZ ws e.px) B zx e.zx = true ∧
      fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xl B.yl = true ∧ fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xl B.yh = true ∧
      fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xh B.yl = true ∧ fitsZ e (avZ ws e.px) c.toNat a rx rz s B.xh B.yh = true := by
  unfold modeI at h
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨g1, g2a, g2b, g2c, g3, g4, g5, g7, g8, g9, g10, g11, g12, g13⟩ := h
    exact ⟨c, hc, g1, ⟨g2a, g2b, g2c⟩, AVZ.isLen_eq g3, AVZ.isBase_eq g4,
      g5.imp_right (fun h => ⟨AVZ.isDbase_eq h.1, AVZ.isDlen_eq h.2⟩), g7, g8, g9, g10, g11, g12, g13⟩
  · cases h

theorem modeII_spec {e : EntZ} {ws : List AVZ} {B : Box} {a rx rz s : Nat} (h : modeII e ws B a rx rz s = true) :
    neverZ (avZ ws e.px) B e.zx = true ∧ (e.B.yl ≤ e.B.yh ∧ e.B.nz ≤ e.B.yl) ∧ fitsN e (avZ ws e.px) a rx rz s B.xl B.yl = true ∧
      fitsN e (avZ ws e.px) a rx rz s B.xl B.yh = true ∧ fitsN e (avZ ws e.px) a rx rz s B.xh B.yl = true ∧
      fitsN e (avZ ws e.px) a rx rz s B.xh B.yh = true := by
  simp only [modeII, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨g1, g2, g2', g3, g4, g5, g6⟩ := h
  exact ⟨g1, ⟨g2, g2'⟩, g3, g4, g5, g6⟩

/-- The words of a call of the dispatcher are as `entryZ` says, for the tracked words of that call. -/
theorem entryZ_holds {P : ParZ} {e : EntZ} {p : LP} {k l : W} {ws : List W} (hn : ws.length = P.n)
    (h0 : ∀ w, ws[0]? = some w → w = k) (hx : ∀ w, ws[e.px]? = some w → w = p.x)
    (hi : e.zi = false → ∀ w, ws[e.pi]? = some w → w.toInt = p.i.toInt)
    (hl : ∀ w, ws[e.pl]? = some w → w = p.l) (hb : ∀ w, ws[e.pb]? = some w → w = p.b)
    (hdb : ∀ w, ws[e.pdb]? = some w → w = p.db) (hdl : ∀ w, ws[e.pdl]? = some w → w = p.dl)
    (hidx : l.toNat = P.idx) :
    List.Forall₂ (AVZ.Holds p) (entryZ P k.toNat e) (ws ++ [l]) := by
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
        · rename_i h
          obtain ⟨hz, rfl⟩ := h
          show _ = p.i.toInt + 0
          rw [hi hz _ (List.getElem?_eq_getElem hi'), Int.add_zero]
        · split
          · rename_i h; subst h
            exact hl _ (List.getElem?_eq_getElem hi')
          · split
            · rename_i h; subst h
              exact hb _ (List.getElem?_eq_getElem hi')
            · split
              · rename_i h; subst h
                exact hdb _ (List.getElem?_eq_getElem hi')
              · split
                · rename_i h; subst h
                  exact hdl _ (List.getElem?_eq_getElem hi')
                · trivial
  · show l = BitVec.ofNat 64 P.idx
    rw [← hidx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **callZ_sound.** Z-CALL is right: the callee's tracked words p' (its x from X-CALL, its words from the call, its Z the
    caller's less c in mode (i), its box's z low end in mode (ii)) make its entry words, its box and its ZP hold, and its claim
    with the price so far fits in the caller's. -/
theorem callZ_sound {P : ParZ} {a rx rz : Nat} {zi : Bool} {zx : Int} {wsA : List AVZ} {B : Box} {s : Nat} {p : LP}
    {m : WMem} {ws : List W} {l : W} (hcall : callOkZ P a rx rz zi zx wsA B s = true)
    (hws : List.Forall₂ (AVZ.Holds p) wsA ws) (hB : InZ B p) (hz : zi = true → p.i = 0)
    (hZ : (p.x.toNat : Int) ≤ zx → ZP m p) (hidx : l.toNat = P.idx) :
    ∃ (k : Nat) (e : EntZ) (p' : LP), P.T[k]? = some e ∧ List.Forall₂ (AVZ.Holds p') (entryZ P k e) (ws ++ [l]) ∧
      InZ (zkB P.zknown e.zx e.B) p' ∧ (e.zi = true → p'.i = 0) ∧ ((p'.x.toNat : Int) ≤ e.zx → ZP m p') ∧
      s + (e.a + e.rx * p'.x.toNat + e.rz * p'.Z) ≤ a + rx * p.x.toNat + rz * p.Z := by
  obtain ⟨k, e, g0, ge, gn, gz, gx, gm⟩ := callOkZ_spec hcall
  obtain ⟨x', hx1, hx2, hx3, hx4⟩ := x_val (pos := e.px) gx hB (fun w hw => holds_avZ hws e.px hw)
  have hent : ∀ (Z' : Nat) (f' : Nat → Bool), List.Forall₂ (AVZ.Holds ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, ws[e.pb]?.getD 0,
      ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0, Z', f'⟩) (entryZ P k.toNat e) (ws ++ [l]) := fun Z' f' =>
    entryZ_holds (by rw [← hws.length_eq]; exact gn)
      (fun w hw => by have := holds_avZ hws 0 hw; rw [g0] at this; exact this)
      hx1 (fun _ w hw => by simp only [hw, Option.getD_some]) (fun w hw => by simp only [hw, Option.getD_some])
      (fun w hw => by simp only [hw, Option.getD_some]) (fun w hw => by simp only [hw, Option.getD_some])
      (fun w hw => by simp only [hw, Option.getD_some]) hidx
  have g1 := hB.1
  have g2 := hB.2.1
  have g3 := hB.2.2.1
  have g4 := hB.2.2.2.1
  rcases gm with gm | gm
  · obtain ⟨c, hc1, hc0, ⟨hc2, hdr, hnz⟩, hpl, hpb, hpd, hy1, hy2, hreg, c1, c2, c3, c4⟩ := modeI_spec gm
    have hi' := ioff_sound hc1 (holds_getDZ hws e.pi fun h => by rw [h] at hc1; simp [ioff] at hc1) hz
    have hl' : ws[e.pl]?.getD 0 = p.l := by
      have := holds_word hws hpl (fun h => AVZ.noConfusion h); exact this
    have hb' : ws[e.pb]?.getD 0 = p.b := by
      have := holds_word hws hpb (fun h => AVZ.noConfusion h); exact this
    have hB2 : InZ e.B ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, ws[e.pb]?.getD 0, ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0,
        p.Z - c.toNat, fun k => p.f (k + c.toNat)⟩ :=
      ⟨hx2, hx3, (show e.B.yl ≤ p.Z - c.toNat by omega), (show p.Z - c.toNat ≤ e.B.yh by omega), fun k hk => by
        have := hB.2.2.2.2 (k + c.toNat) (by omega)
        exact ⟨show k < p.Z - c.toNat by omega, this.2⟩⟩
    have hZ2 : ((x'.toNat : Nat) : Int) ≤ e.zx → ZP m ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, ws[e.pb]?.getD 0,
        ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0, p.Z - c.toNat, fun k => p.f (k + c.toNat)⟩ := fun hx' => by
      have hzp := hZ (regionOk_sound hreg g2 (by omega))
      refine ZP_call (c := c.toNat) hzp hB hb' hl' ?_ (show (ws[e.pi]?.getD 0).toInt = p.i.toInt + ((c.toNat : Nat) : Int) by omega)
        (show p.Z - c.toNat + c.toNat = p.Z by omega) (show x'.toNat + (c.toNat - B.nz) ≤ p.x.toNat by rw [hx4]; exact dropOk_sound gx hdr g1)
        (fun _ => rfl)
      rcases hpd with hnd | ⟨hpdb, hpdl⟩
      · left
        show ws[e.pdl]?.getD 0 = 0
        rw [List.getElem?_eq_none (by have := hws.length_eq; omega)]; rfl
      · right
        have hdb' : ws[e.pdb]?.getD 0 = p.db := by
          have := holds_word hws hpdb (fun h => AVZ.noConfusion h); exact this
        have hdl' : ws[e.pdl]?.getD 0 = p.dl := by
          have := holds_word hws hpdl (fun h => AVZ.noConfusion h); exact this
        exact ⟨hdb', hdl'⟩
    refine ⟨k.toNat, e, ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, ws[e.pb]?.getD 0, ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0,
      p.Z - c.toNat, fun k => p.f (k + c.toNat)⟩, ge, hent _ _, zkB_sound hB2 hZ2, (fun h => by rw [gz] at h; cases h), hZ2, ?_⟩
    have hin := fits_insideI gx (show c.toNat ≤ B.yl by omega) c1 c2 c3 c4 g1 g2 g3 g4
    show s + (e.a + e.rx * x'.toNat + e.rz * (p.Z - c.toNat)) ≤ a + rx * p.x.toNat + rz * p.Z
    rw [hx4]; omega
  · obtain ⟨hnv, ⟨hyy, hny⟩, c1, c2, c3, c4⟩ := modeII_spec gm
    have hB2 : InZ e.B ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, ws[e.pb]?.getD 0, ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0,
        e.B.yl, fun _ => false⟩ := ⟨hx2, hx3, Nat.le_refl _, hyy, fun k hk => ⟨show k < e.B.yl by omega, rfl⟩⟩
    have hZ2 : ((x'.toNat : Nat) : Int) ≤ e.zx → ZP m ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, ws[e.pb]?.getD 0,
        ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0, e.B.yl, fun _ => false⟩ := fun hx' => by
      have := neverZ_sound hnv g1
      exfalso; omega
    refine ⟨k.toNat, e, ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0, ws[e.pb]?.getD 0, ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0,
      e.B.yl, fun _ => false⟩, ge, hent _ _, zkB_sound hB2 hZ2, (fun h => by rw [gz] at h; cases h), hZ2, ?_⟩
    have hin := fits_insideII gx c1 c2 c3 c4 g1 g2 g3 g4
    show s + (e.a + e.rx * x'.toNat + e.rz * e.B.yl) ≤ a + rx * p.x.toNat + rz * p.Z
    rw [hx4]; omega

/-! ## Runs -/

section
variable {tbl : Table}

/-- **chkLetZ_sound.** Inside a let-block whose continuation is right for runs of fewer than N steps (from any memory where ZP
    holds as the claim asks), an accepted first part's runs of N steps cost what the claim allows. -/
theorem chkLetZ_sound {P : ParZ} (hnt : tbl.length = P.nt) {a rx rz : Nat} {zi : Bool} {zx : Int}
    {kont : List AVZ → Box → Nat → Bool} {c₂ : WCode} {ρo : List W} {p : LP} (hz : zi = true → p.i = 0) :
    ∀ (N : Nat), (∀ n, n < N → ∀ (wsA : List AVZ) (ws : List W) (B : Box) (s : Nat) (m : WMem) (W₁ : WSt × WMem),
        kont wsA B s = true → List.Forall₂ (AVZ.Holds p) wsA ws → InZ B p → ((p.x.toNat : Int) ≤ zx → ZP m p) →
        WN tbl n (.run c₂ (ws ++ ρo) [], m) W₁ →
        ∃ t, s + t ≤ a + rx * p.x.toNat + rz * p.Z ∧ WC tbl t (.run c₂ (ws ++ ρo) [], m) W₁) →
      ∀ {c : WCode} {ρA : List AVZ} {ρ : List W} {B : Box} {s : Nat} {m : WMem} {W₁ : WSt × WMem},
      chkLetZ P a rx rz zi zx kont c ρA B s = true → List.Forall₂ (AVZ.Holds p) ρA ρ → InZ B p →
      ((p.x.toNat : Int) ≤ zx → ZP m p) → WN tbl N (.run c ρ [(c₂, ρo)], m) W₁ →
      ∃ t, s + t ≤ a + rx * p.x.toNat + rz * p.Z ∧ WC tbl t (.run c ρ [(c₂, ρo)], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hk c ρA ρ B s m W₁ hc hρ hB hZ hr
  have hcost := chkLetZ_cost hc hB
  have hn := InZ.not_empty hB
  have hlow := low_leZ (a := a) (rx := rx) (rz := rz) hB
  cases hr with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs hr =>
    rename_i n W'
    have hs0 := hs
    cases c with
    | ret o =>
      simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      cases he : evalW ρ o with
      | ok ws =>
        simp only [he, Option.some.injEq] at hs; subst hs
        exact glue hnt hs0 (hk n (by omega) _ ws B _ m W₁ hc.2 (evalAZ_sound hρ o he) hB hZ hr)
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      | bad => simp [he] at hs
    | letE c₁ c₃ =>
      cases c₁ <;> simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hc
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
          have := ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (List.rel_append (evalAZ_sound hρ o he) hρ) hB hZ hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
    | load off i c =>
      simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          rcases hc.2 with hneg | hc2
          · have hneg' := negIdxZ_sound hneg (holds_headZ (evalAZ_sound hρ i he))
            exact absurd hin.1 (by omega)
          have hv := ldZ_sound (vl := avZ ρA (off + 1)) (holds_avZ hρ off hb) (holds_headZ (evalAZ_sound hρ i he)) hz hB hZ
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc2 (.cons hv hρ) hB hZ hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | store off i v c =>
      simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨-, hdb⟩, hdl⟩, hc2⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw x hb hl hi hv
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hb' : base = p.db := by
            have := holds_avZ hρ off hb; rw [AVZ.isDbase_eq hdb] at this; exact this
          have hl' : len = p.dl := by
            have := holds_avZ hρ (off + 1) hl; rw [AVZ.isDlen_eq hdl] at this; exact this
          subst hb' hl'
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc2 (.cons trivial (.cons trivial hρ)) hB
            (fun hx => ZP_store (hZ hx) hin.1 hin.2) hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | mop q os c =>
      simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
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
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (.cons (mopZ_sound (evalAZ_sound hρ _ he) hd ha) hρ) hB hZ hr)
    | case _ _ _ _ _ => simp [chkLetZ] at hc
    | ite o c₁ c₃ =>
      simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_headZ (evalAZ_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.1.2 hρ (zkB_sound (refineZ_sound (t := true) hw hB) hZ) hZ hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 hρ (zkB_sound (refineZ_sound (t := false) hw hB) hZ) hZ hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y => simp [chkLetZ, hn] at hc

/-- **chkZ_sound.** An accepted code's runs cost what the claim allows, if every label's code is accepted. -/
theorem chkZ_sound {P : ParZ} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : ∀ (k : Nat) (e : EntZ), P.T[k]? = some e →
      chkZ P e.a e.rx e.rz e.zi e.zx body (entryZ P k e) (zkB P.zknown e.zx e.B) 0 = true) :
    ∀ (N : Nat) {c : WCode} {ρA : List AVZ} {ρ : List W} {p : LP} {B : Box} {s a rx rz : Nat} {zi : Bool} {zx : Int}
      {m : WMem} {W₁ : WSt × WMem},
      chkZ P a rx rz zi zx c ρA B s = true → List.Forall₂ (AVZ.Holds p) ρA ρ → InZ B p → (zi = true → p.i = 0) →
      ((p.x.toNat : Int) ≤ zx → ZP m p) →
      WN tbl N (.run c ρ [], m) W₁ → ∃ t, s + t ≤ a + rx * p.x.toNat + rz * p.Z ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c ρA ρ p B s a rx rz zi zx m W₁ hc hρ hB hz hZ hr
  have hcost := chkZ_cost hc hB
  have hn := InZ.not_empty hB
  have hlow := low_leZ (a := a) (rx := rx) (rz := rz) hB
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
      simp only [chkZ, hn, Bool.false_or] at hc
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
            have := ih n (by omega) hc.2 (List.rel_append (evalAZ_sound hρ o he) hρ) hB hz hZ hr
            rw [h7, Nat.add_assoc s 7]; exact this
          · exact glue hnt hs1 (ended rfl hr (by omega))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [stepW, Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        rw [h7]
        exact chkLetZ_sound (c₂ := c₂) (ρo := ρ) hnt hz n
          (fun n' hn' wsA ws B' s' m' W' hkt hws hB' hZ' hr' =>
            ih n' (by omega) hkt (List.rel_append hws hρ) hB' hz hZ' hr')
          hc.2 hρ hB hZ hr
    | load off i c =>
      simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hv := ldZ_sound (vl := avZ ρA (off + 1)) (holds_avZ hρ off hb) (holds_headZ (evalAZ_sound hρ i he)) hz hB hZ
          exact glue hnt hs0 (ih n (by omega) hc.2 (.cons hv hρ) hB hz hZ hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | store off i v c =>
      simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨-, hdb⟩, hdl⟩, hc2⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw x hb hl hi hv
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hb' : base = p.db := by
            have := holds_avZ hρ off hb; rw [AVZ.isDbase_eq hdb] at this; exact this
          have hl' : len = p.dl := by
            have := holds_avZ hρ (off + 1) hl; rw [AVZ.isDlen_eq hdl] at this; exact this
          subst hb' hl'
          exact glue hnt hs0 (ih n (by omega) hc2 (.cons trivial (.cons trivial hρ)) hB hz
            (fun hx => ZP_store (hZ hx) hin.1 hin.2) hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | mop q os c =>
      simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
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
            exact glue hnt hs0 (ih n (by omega) hc.2 (.cons (mopZ_sound (evalAZ_sound hρ _ he) hd ha) hρ) hB hz hZ hr)
    | case _ _ _ _ _ => simp [chkZ] at hc
    | ite o c₁ c₂ =>
      simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_headZ (evalAZ_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) hc.1.2 hρ (zkB_sound (refineZ_sound (t := true) hw hB) hZ) hz hZ hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 hρ (zkB_sound (refineZ_sound (t := false) hw hB) hZ) hz hZ hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y =>
      simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hl⟩, hcall⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i l ws hf hy
        have hlv := holds_headZ (evalAZ_sound hρ f hf)
        have hidx : l.toNat = P.idx := by
          split at hl
          · rename_i l' hl'
            rw [hl'] at hlv
            rw [show l = l' from hlv]; exact of_decide_eq_true hl
          · cases hl
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        obtain ⟨k, e, p', ge, hent, hB2, hz2, hZ2, hfit⟩ := callZ_sound hcall (evalAZ_sound hρ y hy) hB hz hZ hidx
        obtain ⟨t, t1, t2⟩ := ih n (by omega) (hT _ e ge) hent hB2 hz2 hZ2 hr
        exact ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs

theorem labelsZ_spec {P : ParZ} {body : WCode} : ∀ {es : List EntZ} {k : Nat}, labelsZ P body es k = true →
    ∀ (i : Nat) (e : EntZ), es[i]? = some e →
      chkZ P e.a e.rx e.rz e.zi e.zx body (entryZ P (k + i) e) (zkB P.zknown e.zx e.B) 0 = true
  | [], _, _, i, e, he => by simp at he
  | e₀ :: es, k, h, i, e, he => by
    simp only [labelsZ, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; exact h.1
    | succ i =>
      have := labelsZ_spec h.2 i e (by simpa using he)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

/-- **cheap_labelZ.** If the checker accepts every label, then from label k, with (x, Z) in its box and ZP where x ≤ zx, every
    run costs at most a + rx * x + rz * Z. -/
theorem cheap_labelZ {P : ParZ} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsZ P body P.T 0 = true) {k : Nat} {e : EntZ} (he : P.T[k]? = some e) {p : LP} {ρ : List W}
    (hρ : List.Forall₂ (AVZ.Holds p) (entryZ P k e) ρ) (hB : InZ e.B p) (hz : e.zi = true → p.i = 0) (m : WMem)
    (hZ : (p.x.toNat : Int) ≤ e.zx → ZP m p) :
    Cheap tbl (e.a + e.rx * p.x.toNat + e.rz * p.Z) (.run body ρ [], m) := by
  have hT' : ∀ (k : Nat) (e : EntZ), P.T[k]? = some e →
      chkZ P e.a e.rx e.rz e.zi e.zx body (entryZ P k e) (zkB P.zknown e.zx e.B) 0 = true :=
    fun k e he => by have := labelsZ_spec hT k e he; rwa [Nat.zero_add] at this
  intro N W₁ hr
  obtain ⟨t, t1, t2⟩ := chkZ_sound hnt hbody hT' N (hT' k e he) hρ (zkB_sound hB hZ) hz hZ hr
  exact ⟨t, by omega, t2⟩

/-! ## The code before the first call: it is right -/

theorem leadZ_mono {P : ParZ} {fA wsA : List AVZ} {s' : Nat} : ∀ (c : WCode) {ρA : List AVZ} {s : Nat},
    leadZ P c ρA s = some (s', fA, wsA) → s + cost P.nt c ≤ s'
  | .letE c₁ c₂, ρA, s, h => by
    cases c₁ <;> simp only [leadZ, reduceCtorEq] at h
    have := leadZ_mono c₂ h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | .load off i c, ρA, s, h => by simp only [leadZ] at h; have := leadZ_mono c h; omega
  | .mop q os c, ρA, s, h => by simp only [leadZ] at h; have := leadZ_mono c h; omega
  | .app f x, ρA, s, h => by simp only [leadZ, Option.some.injEq, Prod.mk.injEq] at h; omega
  | .ret _, _, _, h => by simp [leadZ] at h
  | .store _ _ _ _, _, _, h => by simp [leadZ] at h
  | .ite _ _ _, _, _, h => by simp [leadZ] at h
  | .case _ _ _ _ _, _, _, h => by simp [leadZ] at h

/-- The main code has no store, so its memory at the call is its memory at the start. -/
theorem leadZ_sound {P : ParZ} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body)) {p : LP}
    {B s' : Nat} {fA wsA : List AVZ} {m : WMem} (hf : ∀ l, List.Forall₂ (AVZ.Holds p) fA [l] → l.toNat = P.idx)
    (hB : ∀ ws l, l.toNat = P.idx → List.Forall₂ (AVZ.Holds p) wsA ws → Cheap tbl B (.run body (ws ++ [l]) [], m)) :
    ∀ (c : WCode) {ρA : List AVZ} {ρ : List W} {s n : Nat} {W₁ : WSt × WMem}, leadZ P c ρA s = some (s', fA, wsA) →
      List.Forall₂ (AVZ.Holds p) ρA ρ → WN tbl n (.run c ρ [], m) W₁ → ∃ t, s + t ≤ s' + B ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro c
  induction c with
  | ret _ => intro _ _ _ _ _ h; simp [leadZ] at h
  | store _ _ _ _ _ => intro _ _ _ _ _ h; simp [leadZ] at h
  | ite _ _ _ _ _ => intro _ _ _ _ _ h; simp [leadZ] at h
  | case _ _ _ _ _ _ _ => intro _ _ _ _ _ h; simp [leadZ] at h
  | letE c₁ c₂ _ ih =>
    intro ρA ρ s n W₁ h hρ hr
    have hcost := leadZ_mono _ h
    cases c₁ <;> simp only [leadZ, reduceCtorEq] at h
    rename_i o _
    have hc2 := leadZ_mono _ h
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
          have := ih h (List.rel_append (evalAZ_sound hρ o he) hρ) hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
  | load off i c ih =>
    intro ρA ρ s n W₁ h hρ hr
    have hcost := leadZ_mono _ h
    simp only [leadZ] at h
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
    intro ρA ρ s n W₁ h hρ hr
    have hcost := leadZ_mono _ h
    simp only [leadZ] at h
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
            exact glue hnt hs0 (ih h (.cons (mopZ_sound (evalAZ_sound hρ _ he) hd ha) hρ) hr)
  | app f y =>
    intro ρA ρ s n W₁ h hρ hr
    have hcost := leadZ_mono _ h
    simp only [leadZ, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr with
    | refl => exact ⟨0, by omega, .refl _⟩
    | step hs hr =>
      have hs0 := hs
      simp only [stepW] at hs
      split at hs
      · rename_i l ws he hy
        have hidx := hf l (evalAZ_sound hρ f he)
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        obtain ⟨t, t1, t2⟩ := hB ws l hidx (evalAZ_sound hρ y hy) _ _ hr
        exact glue hnt hs0 ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr (by omega))
      · cases hs

/-- The main code's words are as `mainZ` says, with the src length, src base, dst base and dst length its words lj, lb, ldb,
    ldl, for any x and Z. -/
theorem mainZ_holds {n₀ lb lj ldb ldl : Nat} {ρ₀ : List W} (hn : ρ₀.length = n₀) (x : W) (Z : Nat) (f : Nat → Bool) :
    List.Forall₂ (AVZ.Holds ⟨x, 0, ρ₀[lj]?.getD 0, ρ₀[lb]?.getD 0, ρ₀[ldb]?.getD 0, ρ₀[ldl]?.getD 0, Z, f⟩)
      (mainZ n₀ lb lj ldb ldl) ρ₀ := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [mainZ, hn], fun i hi hi' => ?_⟩
  simp only [mainZ, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  split
  · rename_i h
    show ρ₀[i] = ρ₀[lb]?.getD 0
    rw [← h, List.getElem?_eq_getElem hi', Option.getD_some]
  · split
    · rename_i h
      show ρ₀[i] = ρ₀[lj]?.getD 0
      rw [← h, List.getElem?_eq_getElem hi', Option.getD_some]
    · split
      · rename_i h
        show ρ₀[i] = ρ₀[ldb]?.getD 0
        rw [← h, List.getElem?_eq_getElem hi', Option.getD_some]
      · split
        · rename_i h
          show ρ₀[i] = ρ₀[ldl]?.getD 0
          rw [← h, List.getElem?_eq_getElem hi', Option.getD_some]
        · trivial

/-- **cheap_mainZ.** The bound for a whole program: the main code's price, and the claim of its first label at its first x,
    for any Z with (x, Z) in that label's box and ZP (index 0) where x is at most its threshold. -/
theorem cheap_mainZ {P : ParZ} (hnt : tbl.length = P.nt) {body main : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsZ P body P.T 0 = true) {n₀ lb lj ldb ldl s k : Nat} {w1 : W}
    (hstart : startZ P main n₀ lb lj ldb ldl = some (s, k, w1)) {e : EntZ} (he : P.T[k]? = some e) {ρ₀ : List W}
    (hn : ρ₀.length = n₀) (Z : Nat) (f : Nat → Bool) (m : WMem)
    (hB : InZ e.B ⟨w1, 0, ρ₀[lj]?.getD 0, ρ₀[lb]?.getD 0, ρ₀[ldb]?.getD 0, ρ₀[ldl]?.getD 0, Z, f⟩)
    (hZ : (w1.toNat : Int) ≤ e.zx → ZP m ⟨w1, 0, ρ₀[lj]?.getD 0, ρ₀[lb]?.getD 0, ρ₀[ldb]?.getD 0, ρ₀[ldl]?.getD 0, Z, f⟩) :
    Cheap tbl (s + (e.a + e.rx * w1.toNat + e.rz * Z)) (.run main ρ₀ [], m) := by
  unfold startZ at hstart
  split at hstart
  · rename_i s' fA wsA hl
    split at hstart
    · rename_i l k' hf h0
      split at hstart
      · rename_i e' he'
        split at hstart
        · rename_i w1' hp1
          split at hstart
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hstart
            obtain ⟨rfl, rfl, rfl⟩ := hstart
            have hee : e = e' := by rw [he] at he'; exact Option.some.inj he'
            subst hee
            obtain ⟨hc1, hc2, hc3, hc4, hc5, hc67⟩ := hcond
            intro N W₁ hr
            have hρ := mainZ_holds (lb := lb) (lj := lj) (ldb := ldb) (ldl := ldl) hn w1' Z f
            obtain ⟨t, t1, t2⟩ := leadZ_sound hnt hbody
              (p := ⟨w1', 0, ρ₀[lj]?.getD 0, ρ₀[lb]?.getD 0, ρ₀[ldb]?.getD 0, ρ₀[ldl]?.getD 0, Z, f⟩)
              (B := e.a + e.rx * w1'.toNat + e.rz * Z) (m := m)
              (fun l₁ h => by have := holds_avZ h 0 rfl; rw [hf] at this; rw [show l₁ = l from this]; exact hc1)
              (fun ws l₁ hidx hws => cheap_labelZ hnt hbody hT he
                (entryZ_holds (by rw [← hws.length_eq]; exact hc2)
                  (fun w hw => by have := holds_avZ hws 0 hw; rw [h0] at this; exact this)
                  (fun w hw => by have := holds_avZ hws e.px hw; rw [hp1] at this; exact this)
                  (fun hz => by rw [hc3] at hz; cases hz)
                  (fun w hw => by have := holds_avZ hws e.pl hw; rw [AVZ.isLen_eq hc4] at this; exact this)
                  (fun w hw => by have := holds_avZ hws e.pb hw; rw [AVZ.isBase_eq hc5] at this; exact this)
                  (fun w hw => by
                    rcases hc67 with ⟨hn6, -⟩ | ⟨hc6, -⟩
                    · rw [List.getElem?_eq_none (by have := hws.length_eq; omega)] at hw; cases hw
                    · have := holds_avZ hws e.pdb hw; rw [AVZ.isDbase_eq hc6] at this; exact this)
                  (fun w hw => by
                    rcases hc67 with ⟨-, hn7⟩ | ⟨-, hc7⟩
                    · rw [List.getElem?_eq_none (by have := hws.length_eq; omega)] at hw; cases hw
                    · have := holds_avZ hws e.pdl hw; rw [AVZ.isDlen_eq hc7] at this; exact this) hidx)
                hB (fun _ => rfl) m hZ)
              main hl hρ hr
            exact ⟨t, by omega, t2⟩
          · cases hstart
        · cases hstart
      · cases hstart
    · cases hstart
  · cases hstart

end

end Brownfield.NSZN
#print axioms Brownfield.NSZN.chkZ_sound
#print axioms Brownfield.NSZN.callZ_sound
#print axioms Brownfield.NSZN.cheap_mainZ
