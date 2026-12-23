/-
  STATUS-vir row 734 stage 4c (PREDICTIONS-HARDENED-ZV-5): the HARDENED size function (T's `--poison-join` term) on its MAIN
  side at the name "a": the word run of its table from G's start state stops, and no state on the way has a reason to return
  RES at `layZ` (WRunOk's linear walk, kernel `decide`; fuel 1000 is a bound, not the stop index), so `left_of_noRes` drops the
  resource disjunct of `cares_size_x86j_closedZ`. The statement of `cares_size_x86j_mainZ` is INFERRED, never typed.
-/
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.WRunOk

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-- G's start state for the hardened instance at "a". -/
def s0Zj : WSt × WMem := (.run (lower2T Γzj eTyJ []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okZj : okRun layZ (lower2T Γzj eTyJ []).2 1000 s0Zj = true := by decide +kernel

/-- **cares_size_x86j_mainZ.** At "a" the hardened compiled size function's x86 run is R3-related to a word run that ends `done`
    with a word VRel-related to z + 2 = 3. No hypothesis, no resource disjunct. -/
def cares_size_x86j_mainZ := left_of_noRes cares_size_x86j_closedZ (okRun_sound okZj)

end Brownfield.S2BX

open Brownfield.S2BX Brownfield.S2BS Brownfield.WRD VIRC in
#eval (List.range 1001).find? (fun j => (stepW (lower2T Γzj eTyJ []).2 (runWS (lower2T Γzj eTyJ []).2 j s0Zj)).isNone)

#check @Brownfield.S2BX.cares_size_x86j_mainZ
#print axioms Brownfield.S2BX.okZj
#print axioms Brownfield.S2BX.cares_size_x86j_mainZ
