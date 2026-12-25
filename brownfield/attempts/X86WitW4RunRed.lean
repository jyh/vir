/-
  STATUS-vir row 807 (c), step 2 RED: X86WitW4Run's GENERIC section alone, ONE change (of_endB's `none` branch without `cases h`): the whole's SOURCE RUN at the statement's store, in the
  KERNEL. ONE Boolean check (`endOK N4 = true`: `run₂ N4` ends at a `ret` whose atom evaluates) by `decide +kernel`; a
  GENERIC lemma turns it into the run's end and the atom's value; then `cares_whole_x86j_value_w4` and `_out_w4` are closed.
  The interpreter counted 1,789 steps to the `ret` at σ4 (bf-863); N4 = 2000.
-/
import Brownfield.S2B.X86WitW4

namespace Brownfield.WR4K
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BW4

/-! ### GENERIC: a Boolean end check gives the run's end and its value -/

/-- The atom a configuration returns (a default when it is not a `ret`). -/
def retAtom (c : Config) : Atom₂ := match c.1 with
  | .ret a => a
  | _ => .var 0

/-- A configuration is a `ret` whose atom evaluates. -/
def endB (c : Config) : Bool := match c.1 with
  | .ret a => (Atom.eval a).isSome
  | _ => false

theorem of_endB {c : Config} (h : endB c = true) :
    c = (.ret (retAtom c), c.2) ∧ Atom.eval (retAtom c) = some ((Atom.eval (retAtom c)).getD (.var 0)) := by
  obtain ⟨e, σ⟩ := c
  cases e with
  | ret a =>
    refine ⟨rfl, ?_⟩
    simp only [endB] at h
    simp only [retAtom]
    cases hv : Atom.eval a with
    | some v => rfl
    | none => rw [hv] at h
  | _ => simp [endB] at h

end Brownfield.WR4K

#print axioms Brownfield.WR4K.of_endB
