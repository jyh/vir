/-
  STATUS-vir row 807 (c), step 2 (copied from attempts/WholeRunW4Kernel.lean, green at bf-864): the whole's SOURCE RUN at the statement's store, in the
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
    | none => rw [hv] at h; cases h
  | _ => simp [endB] at h

/-! ### The run at σ4 -/

def cfg4 : Config :=
  (instL 0 [.const (.cap c4), .const (.cap l4), .const (.cap b4), .const (.cap p0Z)] (eTyWj 1 1 4660 1 0), σ4 ⊎ Store.empty)

def N4 : Nat := 2000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The run's end, decided by the kernel. -/
theorem end4 : endB (run₂ N4 cfg4) = true := by decide +kernel

def a4 : Atom₂ := retAtom (run₂ N4 cfg4)
def w4 : Atom₂ := (Atom.eval a4).getD (.var 0)

theorem r4_eq : run₂ N4 cfg4 = (.ret a4, (run₂ N4 cfg4).2) := (of_endB end4).1
theorem ev4 : Atom.eval a4 = some w4 := (of_endB end4).2

theorem steps4 : Steps₂ cfg4 (.ret a4, (run₂ N4 cfg4).2) := by
  have h := run₂_steps N4 cfg4
  rw [r4_eq] at h
  exact h

/-! ### The whole's two statements, CLOSED at this instance -/

def cares_whole_x86j_value_closed4 := cares_whole_x86j_value_w4 a4 (run₂ N4 cfg4).2 w4 steps4 ev4
def cares_whole_x86j_out_closed4 := cares_whole_x86j_out_w4 a4 (run₂ N4 cfg4).2 w4 steps4 ev4

end Brownfield.WR4K

#check @Brownfield.WR4K.cares_whole_x86j_value_closed4
#print axioms Brownfield.WR4K.of_endB
#print axioms Brownfield.WR4K.end4
#print axioms Brownfield.WR4K.cares_whole_x86j_value_closed4
#print axioms Brownfield.WR4K.cares_whole_x86j_out_closed4
