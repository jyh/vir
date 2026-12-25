/-
  STATUS-vir row 530, AD2's reds (PREDICTIONS-ADLER-TRIPLE): each new vstep alternative beside a positive control. The controls
  must be green, and each red must fail exactly once, at its own `example`. Importing GreenStep rebuilds sum_copy's proof on the
  changed stepper (a regression check, not one of AD2's arms).
-/
import Brownfield.Stepper
import Brownfield.GreenStep

namespace Brownfield
open VIRC VIRL1 VIRL2

def tr0 : Tm₂ := .ret (.const (.int 0))
def stuck0 : Tm₂ := .app (.const (.int 0)) (.const (.int 0))

/-- (1) control: a checked op whose condition holds (urem by 65521) is one step. -/
example (P : Assn) (x : BitVec 64) :
    Triple P (.letOp (.m (.chk .urem .w64)) [.const (.bits .w64 x), .const (.bits .w64 65521#64)] tunit tr0) (fun _ => P) := by
  vstep; exact ret_rule' rfl (fun _ h => h)

/-- (1) RED: the same op at its fault condition (urem by 0): no rule applies. -/
example (P : Assn) (x : BitVec 64) :
    Triple P (.letOp (.m (.chk .urem .w64)) [.const (.bits .w64 x), .const (.bits .w64 0#64)] tunit tr0) (fun _ => P) := by
  vstep; exact ret_rule' rfl (fun _ h => h)

/-- (2) control: a load inside a one-region precondition. -/
example (p : Int) (f : Int → Int) :
    Triple (RegionAt p 4 f) (.letOp .load [.const (.cap p), .const (.int 3)] tunit tr0) (fun _ => RegionAt p 4 f) := by
  vstep; exact ret_rule' rfl (fun _ h => h)

/-- (2) RED: one cell past the region. -/
example (p : Int) (f : Int → Int) :
    Triple (RegionAt p 4 f) (.letOp .load [.const (.cap p), .const (.int 4)] tunit tr0) (fun _ => RegionAt p 4 f) := by
  vstep; exact ret_rule' rfl (fun _ h => h)

/-- (3) control: a `bits` branch decided from the context takes its one arm. -/
example (P : Assn) (x : BitVec 64) (hx : x.toNat < 3) :
    Triple P (.ite (.const (.bool (Cmp.ult.ap x 3#64))) tr0 stuck0) (fun _ => P) := by
  vstep; exact ret_rule' rfl (fun _ h => h)

/-- (3) RED: undecided, so it splits; the faulting arm is left unproved. -/
example (P : Assn) (x : BitVec 64) :
    Triple P (.ite (.const (.bool (Cmp.ult.ap x 3#64))) tr0 stuck0) (fun _ => P) := by
  vstep; exact ret_rule' rfl (fun _ h => h)

end Brownfield
