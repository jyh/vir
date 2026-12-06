/-
  STATUS-vir row 811 step 2 RED: X86WitW4Main with ONE change, the walk's fuel 2000 -> 1 (false, and small): the WALK in the KERNEL. `okRun lay4 tbl 2000 s0W4 = true` by
  `decide +kernel` (the interpreter: 1,872 word steps to the stop, okRun true at 1900, 2000 and 4000; bf-870). Then WRunOk's
  `left_of_noRes` takes each closed statement of row 807 to its MAIN side: the x86 run reaches `done`, with no resource exit.
-/
import Brownfield.S2B.X86WitW4Run
import Brownfield.S2B.WRunOk

namespace Brownfield.WW4K
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BW4
  Brownfield.WRD Brownfield.WR4K

def s0W4 : WSt × WMem :=
  (.run (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1
    [scaleLay c4, BitVec.ofNat 64 Lc4, scaleLay l4, BitVec.ofNat 64 1, scaleLay b4, BitVec.ofNat 64 1,
     scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σ4 ⊎ Store.empty))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The walk, decided by the kernel: no state of the word run has a reason to return RES at lay4, and it stops. -/
theorem okW4 : okRun lay4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 1 s0W4 = true := by decide +kernel

/-- **The main side of `cares_whole_x86j_value` at this instance**: the x86 run reaches `done`, with words VRel-related to
    query's return code. No hypothesis, and no resource-exit branch. -/
def cares_whole_x86j_value_main4 := left_of_noRes cares_whole_x86j_value_closed4 (okRun_sound okW4)

/-- **The main side of `cares_whole_x86j_out`**: as above, with the output bytes. -/
def cares_whole_x86j_out_main4 := left_of_noRes cares_whole_x86j_out_closed4 (okRun_sound okW4)

end Brownfield.WW4K

#check @Brownfield.WW4K.cares_whole_x86j_value_main4
#print axioms Brownfield.WW4K.okW4
#print axioms Brownfield.WW4K.cares_whole_x86j_value_main4
#print axioms Brownfield.WW4K.cares_whole_x86j_out_main4
