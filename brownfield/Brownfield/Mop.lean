/-
  STATUS-vir row 513 (PREDICTIONS-TL-GREEN G1): ONE program-logic rule for every layer operator. L2's logic states an `OpTriple`
  per region operation and none for `Op.m`. This is that rule, generic in `q`: when `MOp.apply` answers `c` on constant
  arguments, the operator answers `c` and leaves the store unchanged. It is read off `opStep`'s `.m` case and never written per
  operator. A §3 operator at its fault condition has no `c`, so the rule cannot be used there: a green proof must discharge the
  condition first.
-/
import VIRL2.Axioms

namespace Brownfield
open VIRL1 VIRL2

theorem mop_at {P : Assn} (q : MOp) (vs : List Atom₂) (c : Const)
    (h : (VIRL1.constsOf vs).bind q.apply = some c) :
    OpTriple P (.m q) vs (fun v σ => v = .const c ∧ P σ) := by
  intro σ σf hP hd hwf
  exact ⟨.const c, σ, by simp [opStep, h], hd, hwf, rfl, hP⟩

/-- The form a green proof uses: constant arguments written out. -/
theorem mop_at_consts {P : Assn} (q : MOp) (cs : List Const) (c : Const)
    (h : (VIRL1.constsOf (cs.map Atom.const)).bind q.apply = some c) :
    OpTriple P (.m q) (cs.map Atom.const) (fun v σ => v = .const c ∧ P σ) :=
  mop_at q _ c h

end Brownfield

#print axioms Brownfield.mop_at
#print axioms Brownfield.mop_at_consts
