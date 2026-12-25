/-
  STATUS-vir row 996 (PREDICTIONS-STEPS-ADLER NA2): the kernel's evaluation of the two-word checker on adler32_z's 31 claims, again,
  in a file of its own, so that its time and memory can be read around one run (`/usr/bin/time -l`). The module X86AvSteps is built
  already, so this run loads its imports and evaluates the checker once.
-/
import Brownfield.S2B.X86AvSteps

open VIRC Brownfield.S2BS Brownfield.S2BX in
set_option maxRecDepth 200000 in
example (adler len : Int) : Brownfield.NS2.labels2 avP2 (avWBody adler len) avP2.T 0 = true := by by_kernel
