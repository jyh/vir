/- STATUS-vir row 521, step 4 (PREDICTIONS-TARGET-B8 W1): the RED, built before the library file. Not part of the library.
   The witness of X86Witness.lean with ONE declared defect: ret0 is written at rsp0 + 8, not at rsp0, so `DriverCall.ret` is
   decided false. Declared before its build: exactly that 1 error. -/
import Brownfield.X86Concrete

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

def memM : X86.Mem :=
  ((X86.Mem.empty.writeN (layU.rsp0 + 8) layU.ret0 8).writeN (layU.cb + 16) layU.envLo 8).writeN (layU.cb + 24) layU.stkLo 8

def cpuM : X86.Cpu :=
  { regs := { r14 := layU.buf, rbx := layU.cb, r12 := layU.env0, rsp := layU.rsp0 }, rip := base0, mem := memM }

theorem driverCall_m (m : WMem) : S3.DriverCall layU [] m cpuM where
  stopped := by decide
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide
  cb16 := by decide
  cb24 := by decide
  rep := by
    intro a h
    exact False.elim h
  words := by
    intro j h
    exact absurd h (Nat.not_lt_zero j)
  hi := by decide
  stk := by decide

end Brownfield
