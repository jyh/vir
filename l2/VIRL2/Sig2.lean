/-
  O95 layer L2 (OBJECT-L2), Lean arm (amend-16). §1: the signature Σ₂ as an INSTANCE of L1's `Sig` and `ESig`.
  B₂ = {int, bool, unit, cap}; the constants are L1's, `()`, and the runtime-only capabilities ⟨p⟩; P₂ = P₁ (L1's `Prim`,
  interpreted through L1's own `Prim.interp`); O₂ = {alloc, load, store, free} with OBJECT-L2 §1's arities.
  Nothing here edits L1: every L1 name is imported (W8 / Y2).
  The fixed-width modular layer (OBJECT-MODINT; ERRATA-MODINT E2) adds the base type `bits w`, its constants, and ONE
  O constructor `Op.m q` for all of its operators (ModInt.lean). P is unchanged.
-/
import VIRL1
import VIRL2.ModInt

namespace VIRL2
open VIRL1

inductive BTy | int | bool | unit | cap | bits (w : Width)
  deriving DecidableEq, Repr

inductive Const | int (n : Int) | bool (b : Bool) | unit | cap (p : Int) | bits (w : Width) (k : BitVec w.n)
  deriving DecidableEq, Repr

/-- O₂, the four region operations (OBJECT-L2 §1), and the modular layer's operators (OBJECT-MODINT, E2). -/
inductive Op | alloc | load | store | free | m (q : MOp)
  deriving DecidableEq, Repr

def BTy.ofL1 : L1.BTy → BTy
  | .int => .int
  | .bool => .bool

def Const.ofL1 : L1.Const → Const
  | .int n => .int n
  | .bool b => .bool b

def Const.toL1 : Const → Option L1.Const
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | _ => none

def Const.ty : Const → BTy
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit
  | .cap _ => .cap
  | .bits w _ => .bits w

/-- A constant read as a `bits w` value, or `none` at any other type or width. -/
def Const.asBits (w : Width) : Const → Option (BitVec w.n)
  | .bits w' k => if h : w' = w then some (h ▸ k) else none
  | _ => none

/-- The layer's argument base types (OBJECT-MODINT §2–§3). -/
def MOp.args : MOp → List BTy
  | .bin _ w | .cmp _ w | .chk _ w => [.bits w, .bits w]
  | .un _ w | .toIntS w => [.bits w]
  | .zext p | .sext p => [.bits p.lo]
  | .trunc p => [.bits p.hi]
  | .ofInt _ => [.int]
  | .toIntU v => [.bits v.w]

/-- The layer's result base type. -/
def MOp.res : MOp → BTy
  | .bin _ w | .un _ w | .chk _ w | .ofInt w => .bits w
  | .cmp _ _ => .bool
  | .zext p | .sext p => .bits p.hi
  | .trunc p => .bits p.lo
  | .toIntS _ | .toIntU _ => .int

/-- The layer's meaning on constants: `none` at a wrong shape, or at a §3 operator's fault condition. -/
def MOp.apply : MOp → List Const → Option Const
  | .bin o w, [c₁, c₂] => do let a ← c₁.asBits w; let b ← c₂.asBits w; pure (.bits w (o.ap a b))
  | .cmp o w, [c₁, c₂] => do let a ← c₁.asBits w; let b ← c₂.asBits w; pure (.bool (o.ap a b))
  | .un o w, [c] => do let a ← c.asBits w; pure (.bits w (o.ap a))
  | .zext p, [c] => do let a ← c.asBits p.lo; pure (.bits p.hi (a.setWidth p.hi.n))
  | .sext p, [c] => do let a ← c.asBits p.lo; pure (.bits p.hi (a.signExtend p.hi.n))
  | .trunc p, [c] => do let a ← c.asBits p.hi; pure (.bits p.lo (a.setWidth p.lo.n))
  | .ofInt w, [.int z] => some (.bits w (BitVec.ofInt w.n z))
  | .toIntS w, [c] => do let a ← c.asBits w; pure (.int a.toInt)
  | .toIntU v, [c] => do let a ← c.asBits v.w; pure (.int (a.toNat : Int))
  | .chk o w, [c₁, c₂] => do let a ← c₁.asBits w; let b ← c₂.asBits w; let r ← o.ap a b; pure (.bits w r)
  | _, _ => none

/-- P₂ = P₁: a pure operator reads its arguments as L1 constants and answers through L1's interpretation. -/
def pInterp (p : L1.Prim) (cs : List Const) : Option Const :=
  (cs.mapM Const.toL1).bind fun cs₁ => (L1.Prim.interp p cs₁).map Const.ofL1

def Const.toBool : Const → Option Bool
  | .bool b => some b
  | _ => none

/-- Σ₂. Reducible, so `S₂.B` is `BTy` to instance search. -/
@[reducible] def S₂ : Sig where
  B := BTy
  C := Const
  P := L1.Prim
  O := Op
  cTy := Const.ty
  pArgs p := (L1.Prim.args p).map BTy.ofL1
  pRes p := BTy.ofL1 (L1.Prim.res p)
  pInterp := pInterp
  boolTy := .bool
  toBool := Const.toBool

abbrev Ty₂ := Ty S₂.B
abbrev Tm₂ := Tm S₂
abbrev Atom₂ := Atom S₂

def tint : Ty₂ := .base BTy.int
def tbool : Ty₂ := .base BTy.bool
def tunit : Ty₂ := .base BTy.unit
def tcap : Ty₂ := .base BTy.cap

/-- O₂'s arities (OBJECT-L1 §1's effect binder, at OBJECT-L2 §1's table). -/
def Op.args : Op → List Ty₂
  | .alloc => [tint]
  | .load => [tcap, tint]
  | .store => [tcap, tint, tint]
  | .free => [tcap]
  | .m q => q.args.map Ty.base

def Op.res : Op → Ty₂
  | .alloc => tcap
  | .load => tint
  | .store => tcap
  | .free => tunit
  | .m q => .base q.res

def E₂ : ESig S₂ where
  oArgs := Op.args
  oRes := Op.res

theorem lawful : S₂.Lawful where
  pTotal := by
    intro p cs h
    cases p <;>
    first
    | (rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨_, _⟩⟩⟩ <;>
       simp [S₂, L1.Prim.args, BTy.ofL1] at h <;>
       (try cases c₁) <;> (try cases c₂) <;>
       simp_all [S₂, Const.ty, pInterp, Const.toL1, L1.Prim.interp, L1.Prim.res, Const.ofL1, BTy.ofL1])
  boolCanon := by
    intro c h
    cases c with
    | bool b => exact ⟨b, rfl⟩
    | _ => simp [S₂, Const.ty] at h

end VIRL2
