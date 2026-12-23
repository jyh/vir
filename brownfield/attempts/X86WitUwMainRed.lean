/-
  STATUS-vir row 831 step A RED: X86WitUwMain with ONE change, the walk's fuel 1000 -> 1 (false, and small): the W twin's WALK in the KERNEL. `okRun layUw tbl 1000 s0Uw = true`
  by `decide +kernel` (the interpreter: 872 word steps to `done`; okRun false at 872, true at 873, 900 and 1000; bf-937). Then
  WRunOk's `left_of_noRes` takes each of X86WitUwRun's four closed statements (row 830) to its MAIN side: the x86 run reaches
  `done`, with no resource exit.
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS, not addresses, at
  x86 too, so the program is not byte-for-byte sudo's caller.
-/
import Brownfield.S2B.X86WitUwRun
import Brownfield.S2B.WRunOk

namespace Brownfield.WUwK
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BUw
open Brownfield.WRD Brownfield.WRUwK

def s0Uw : WSt × WMem :=
  (.run (lower2T Γuw eTyUw []).1
    [scaleLay a2w, BitVec.ofNat 64 2, scaleLay a1w, BitVec.ofNat 64 2, scaleLay aCw, BitVec.ofNat 64 LcUw,
     scaleLay aNw, BitVec.ofNat 64 4] [], scaleMem (σw ⊎ Store.empty))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The walk, decided by the kernel: no state of the word run has a reason to return RES at layUw, and it stops. -/
theorem okUw : okRun layUw (lower2T Γuw eTyUw []).2 1 s0Uw = true := by decide +kernel

/-- **The main side of `unesc_w_x86j_value` (X1) at ts = [1, 2], s1 = "a", s2 = "b"**: the x86 run reaches `done`, with words
    VRel-related to the source run's value. No hypothesis, and no resource-exit branch. -/
def unesc_w_x86j_value_main_u4 := left_of_noRes unesc_w_x86j_value_closed_u4 (okRun_sound okUw)

/-- **The main side of `unesc_w_x86j_out` (X2)**: as above, with the output bytes. -/
def unesc_w_x86j_out_main_u4 := left_of_noRes unesc_w_x86j_out_closed_u4 (okRun_sound okUw)

/-- **The main side of `unesc_w_x86j_value_code`.** -/
def unesc_w_x86j_value_code_main_u4 := left_of_noRes unesc_w_x86j_value_code_closed_u4 (okRun_sound okUw)

/-- **The main side of `unesc_w_x86j_out_code`.** -/
def unesc_w_x86j_out_code_main_u4 := left_of_noRes unesc_w_x86j_out_code_closed_u4 (okRun_sound okUw)

end Brownfield.WUwK

#check @Brownfield.WUwK.unesc_w_x86j_value_main_u4
#print axioms Brownfield.WUwK.okUw
#print axioms Brownfield.WUwK.unesc_w_x86j_value_main_u4
#print axioms Brownfield.WUwK.unesc_w_x86j_out_main_u4
#print axioms Brownfield.WUwK.unesc_w_x86j_value_code_main_u4
#print axioms Brownfield.WUwK.unesc_w_x86j_out_code_main_u4
