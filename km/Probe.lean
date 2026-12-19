/-
  KM1 and KX2 of s4/PREDICTIONS-S4-MASTER-THEOREMS.md: the compiler that K7 is built over here is this tree's, which has the code form `mop`.
  In k7/, which pins an older compiler, this file fails with an unknown constant.
-/
import K7.RoomRun

open VIRC
#check @WCode.mop
example (q : VIRL2.MOp) (os : List WOpd) (k : WCode) : K7.noCall (.mop q os k) = false := rfl
