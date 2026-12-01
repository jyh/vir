/-
  O95, the fixed-width modular layer (OBJECT-MODINT; ERRATA-MODINT E2), Lean arm. M1, part 1: the layer's operators on
  bit-vectors. Lean core only. Widths are 8, 16, 32 and 64 (§1). Every operator goes in O under one constructor (E2), and its
  meaning is a function on `BitVec` here; `Sig2.lean` lifts it to Σ₂'s constants.
  §2's operators are TOTAL. §3's (`Chk`) answer `none` exactly at their stated fault condition: a shift amount ≥ w; a zero
  divisor; INT_MIN / −1 for the signed division and remainder; an exact result outside the signed (`nsw`) or unsigned (`nuw`)
  range. Division truncates toward zero (core's `BitVec.sdiv`), and the signed remainder takes the dividend's sign
  (`BitVec.srem`), as in C and x86 `idiv`.
-/

namespace VIRL2

/-- §1's widths. -/
inductive Width | w8 | w16 | w32 | w64
  deriving DecidableEq, Repr

def Width.n : Width → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

/-- The width pairs lo < hi, for `zext`, `sext` (lo → hi) and `trunc` (hi → lo). -/
inductive WPair | p8_16 | p8_32 | p8_64 | p16_32 | p16_64 | p32_64
  deriving DecidableEq, Repr

def WPair.lo : WPair → Width
  | .p8_16 | .p8_32 | .p8_64 => .w8
  | .p16_32 | .p16_64 => .w16
  | .p32_64 => .w32

def WPair.hi : WPair → Width
  | .p8_16 => .w16
  | .p8_32 | .p16_32 => .w32
  | .p8_64 | .p16_64 | .p32_64 => .w64

/-- The widths at which `toInt_u` is in the layer (§2: w ≤ 32). -/
inductive Narrow | w8 | w16 | w32
  deriving DecidableEq, Repr

def Narrow.w : Narrow → Width
  | .w8 => .w8
  | .w16 => .w16
  | .w32 => .w32

/-- §2's total binary operators, modulo 2^w. -/
inductive Bin | add | sub | mul | and | or | xor
  deriving DecidableEq, Repr

/-- §2's comparisons. -/
inductive Cmp | eq | slt | sle | ult | ule
  deriving DecidableEq, Repr

/-- §2's total unary operators. -/
inductive Un | neg | not
  deriving DecidableEq, Repr

/-- §3's faulting operators. -/
inductive Chk | shl | lshr | ashr | udiv | urem | sdiv | srem | addNsw | subNsw | mulNsw | addNuw | subNuw | mulNuw
  deriving DecidableEq, Repr

def Bin.ap {n : Nat} : Bin → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

def Cmp.ap {n : Nat} : Cmp → BitVec n → BitVec n → Bool
  | .eq, a, b => decide (a = b)
  | .slt, a, b => a.slt b
  | .sle, a, b => a.sle b
  | .ult, a, b => a.ult b
  | .ule, a, b => a.ule b

def Un.ap {n : Nat} : Un → BitVec n → BitVec n
  | .neg, a => -a
  | .not, a => ~~~a

/-- An integer fits the signed range of width n: −2^(n−1) ≤ z < 2^(n−1). -/
def fitsS (n : Nat) (z : Int) : Bool := decide (-(2 : Int) ^ (n - 1) ≤ z ∧ z < (2 : Int) ^ (n - 1))

/-- The signed division's two fault conditions: a zero divisor, or INT_MIN / −1. -/
def sdivBad {n : Nat} (a b : BitVec n) : Bool := decide (b = 0) || (decide (a = BitVec.intMin n) && decide (b = BitVec.allOnes n))

/-- §3: each answer, or `none` at the operator's fault condition. -/
def Chk.ap {n : Nat} : Chk → BitVec n → BitVec n → Option (BitVec n)
  | .shl, a, b => if b.toNat < n then some (a <<< b.toNat) else none
  | .lshr, a, b => if b.toNat < n then some (a >>> b.toNat) else none
  | .ashr, a, b => if b.toNat < n then some (a.sshiftRight b.toNat) else none
  | .udiv, a, b => if b = 0 then none else some (a / b)
  | .urem, a, b => if b = 0 then none else some (a % b)
  | .sdiv, a, b => if sdivBad a b then none else some (a.sdiv b)
  | .srem, a, b => if sdivBad a b then none else some (a.srem b)
  | .addNsw, a, b => if fitsS n (a.toInt + b.toInt) then some (a + b) else none
  | .subNsw, a, b => if fitsS n (a.toInt - b.toInt) then some (a - b) else none
  | .mulNsw, a, b => if fitsS n (a.toInt * b.toInt) then some (a * b) else none
  | .addNuw, a, b => if a.toNat + b.toNat < 2 ^ n then some (a + b) else none
  | .subNuw, a, b => if b.toNat ≤ a.toNat then some (a - b) else none
  | .mulNuw, a, b => if a.toNat * b.toNat < 2 ^ n then some (a * b) else none

/-- The layer's operators, every one in O (E2). -/
inductive MOp
  | bin (o : Bin) (w : Width)
  | cmp (o : Cmp) (w : Width)
  | un (o : Un) (w : Width)
  | zext (p : WPair)
  | sext (p : WPair)
  | trunc (p : WPair)
  | ofInt (w : Width)
  | toIntS (w : Width)
  | toIntU (v : Narrow)
  | chk (o : Chk) (w : Width)
  deriving DecidableEq, Repr

/-- §2's operators are total; only §3's can fault. -/
def MOp.total : MOp → Bool
  | .chk _ _ => false
  | _ => true

end VIRL2
