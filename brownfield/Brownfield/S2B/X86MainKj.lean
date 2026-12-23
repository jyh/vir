/-
  STATUS-vir row 735 stage 4c (PREDICTIONS-HARDENED-KJ-5): the HARDENED count (T's `--poison-join` term, c-ares 1.11.0) on its MAIN
  side at the name "a": the word run of its table from G's start state stops, and no state on the way has a reason to return RES
  at `layZ` (WRunOk's linear walk, kernel `decide`; fuel 1000 is a bound, not the stop index), so `left_of_noRes` drops the
  resource disjunct of `cares_count_x86j_closedK`. The statement of `cares_count_x86j_mainK` is INFERRED, never typed. GENERATED
  by tools/mk_cares_count_main_kj.py from X86MainZj.lean; the plain count's stop index is printed beside the hardened one.
-/
import Brownfield.S2B.X86WitKj
import Brownfield.S2B.WRunOk
import Brownfield.S2B.TypedKv

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-- G's start state for the hardened count at "a". -/
def s0Kj : WSt × WMem := (.run (lower2T Γkj eTyKj []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okKj : okRun layZ (lower2T Γkj eTyKj []).2 1000 s0Kj = true := by decide +kernel

/-- **cares_count_x86j_mainK.** At "a" the hardened compiled count's x86 run is R3-related to a word run that ends `done` with
    a word VRel-related to cntK = 3. No hypothesis, no resource disjunct. -/
def cares_count_x86j_mainK := left_of_noRes cares_count_x86j_closedK (okRun_sound okKj)

end Brownfield.S2BX

open Brownfield.S2BX Brownfield.S2BS Brownfield.WRD VIRC in
#eval (List.range 1001).find? (fun j => (stepW (lower2T Γkj eTyKj []).2 (runWS (lower2T Γkj eTyKj []).2 j s0Kj)).isNone)

-- the PLAIN count's stop index from the same start state (TypedKv's term), for the poison statements' cost
open Brownfield.S2BX Brownfield.S2BS Brownfield.WRD VIRC VIRL1 VIRL2 Brownfield.LoaderB in
#eval (List.range 1001).find? (fun j => (stepW (lower2T Γk eTyK []).2 (runWS (lower2T Γk eTyK []).2 j
  (.run (lower2T Γk eTyK []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty)))).isNone)

#check @Brownfield.S2BX.cares_count_x86j_mainK
#print axioms Brownfield.S2BX.okKj
#print axioms Brownfield.S2BX.cares_count_x86j_mainK
