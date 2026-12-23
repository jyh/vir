/-
  STATUS-vir row 830 step R RED: X86WitUwRun with ONE change, the run's fuel 900 -> 1 (false, and small): the W twin's SOURCE RUN at X86WitUw's store, in the KERNEL.
  ONE Boolean check (`endB (run₂ NUw cfgUw) = true`: the run ends at a `ret` whose atom evaluates) by `decide +kernel`;
  X86WitW4Run's GENERIC `of_endB` turns it into the run's end and the atom's value; then the four statements applied in
  X86WitUw are closed. The interpreter counted 805 steps to the `ret` at the same contents (step M, bf-925); NUw = 900.
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS, not addresses, at
  x86 too, so the program is not byte-for-byte sudo's caller.
-/
import Brownfield.S2B.X86WitUw
import Brownfield.S2B.X86WitW4Run

namespace Brownfield.WRUwK
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BUw
open Brownfield.WR4K (retAtom endB of_endB)

/-! ### The run at σw -/

def cfgUw : Config :=
  (instL 0 [.const (.cap a2w), .const (.cap a1w), .const (.cap aCw), .const (.cap aNw)] eTyUw, σw ⊎ Store.empty)

def NUw : Nat := 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The run's end, decided by the kernel. -/
theorem endUw : endB (run₂ NUw cfgUw) = true := by decide +kernel

def aUw : Atom₂ := retAtom (run₂ NUw cfgUw)
def wUw : Atom₂ := (Atom.eval aUw).getD (.var 0)

theorem rUw_eq : run₂ NUw cfgUw = (.ret aUw, (run₂ NUw cfgUw).2) := (of_endB endUw).1
theorem evUw : Atom.eval aUw = some wUw := (of_endB endUw).2

theorem stepsUw : Steps₂ cfgUw (.ret aUw, (run₂ NUw cfgUw).2) := by
  have h := run₂_steps NUw cfgUw
  rw [rUw_eq] at h
  exact h

/-! ### The W twin's four x86 statements, CLOSED at this instance -/

def unesc_w_x86j_value_closed_u4 := unesc_w_x86j_value_u4 aUw (run₂ NUw cfgUw).2 wUw stepsUw evUw
def unesc_w_x86j_out_closed_u4 := unesc_w_x86j_out_u4 aUw (run₂ NUw cfgUw).2 wUw stepsUw evUw
def unesc_w_x86j_value_code_closed_u4 := unesc_w_x86j_value_code_u4 aUw (run₂ NUw cfgUw).2 wUw stepsUw evUw
def unesc_w_x86j_out_code_closed_u4 := unesc_w_x86j_out_code_u4 aUw (run₂ NUw cfgUw).2 wUw stepsUw evUw

end Brownfield.WRUwK

#check @Brownfield.WRUwK.unesc_w_x86j_value_closed_u4
#print axioms Brownfield.WRUwK.endUw
#print axioms Brownfield.WRUwK.unesc_w_x86j_value_closed_u4
#print axioms Brownfield.WRUwK.unesc_w_x86j_out_closed_u4
#print axioms Brownfield.WRUwK.unesc_w_x86j_value_code_closed_u4
#print axioms Brownfield.WRUwK.unesc_w_x86j_out_code_closed_u4
