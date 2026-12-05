/-
  STATUS-vir row 729 (PREDICTIONS-CARES-VERSIONS-X86-MAIN, object N2): `cares_versions_x86_closedV` (row 727) on its MAIN side,
  all four conjuncts. At the name "a" each word run stops (count 108, each writer 608, measured by bf-466; the size function 33,
  row 728) and no state on the way has a reason to return RES at its layout, checked by ONE linear walk per run (`okRun`, kernel
  `decide`); `left_of_noRes` then drops each conjunct's resource disjunct. The statement of `cares_versions_x86_mainV` is
  INFERRED from closedV's own, never typed. X86WitEv.lean and X86MainZv.lean are not edited. THIS IS THE RED:
  attempts/X86MainEvMutF.lean (okW one step short of fuel).
-/
import Brownfield.S2B.X86WitEv
import Brownfield.S2B.X86MainZv
import Brownfield.S2B.WRunOk

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.CK (cntK)

/-- The three start states, as `cares_versions_x86_closedV`'s statement names them (bf-461 :494). -/
def s0K : WSt × WMem := (.run (lower2T Γk eTyK []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))
def s0W : WSt × WMem := (.run (lower2T Γw eTyW []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay q1W, BitVec.ofNat 64 (cntK p0Z fnZ 1)] [], scaleMem (σW ⊎ Store.empty))
def s0E : WSt × WMem := (.run (lower2T Γe eTyE []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay q1W, BitVec.ofNat 64 (1 + 2 : Int).toNat] [], scaleMem (σW ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okK : okRun layZ (lower2T Γk eTyK []).2 109 s0K = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem okW : okRun layW (lower2T Γw eTyW []).2 608 s0W = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem okE : okRun layW (lower2T Γe eTyE []).2 609 s0E = true := by decide +kernel

/-- **cares_versions_x86_mainV.** At the name "a", each of the four compiled functions (the 1.11.0 count, the 1.11.0 writer in
    its room, the 1.12.0 size function, the 1.12.0 writer in its room) has an x86 run R3-related to a word run that ends `done`
    with words VRel-related to its L2 value: `cares_versions_x86` on its MAIN side, with no hypothesis. -/
def cares_versions_x86_mainV :=
  And.intro
    (And.intro (left_of_noRes cares_versions_x86_closedV.1.1 (okRun_sound okK))
      (left_of_noRes cares_versions_x86_closedV.1.2 (okRun_sound okW)))
    (And.intro (left_of_noRes cares_versions_x86_closedV.2.1 (noRes_of_runWS stopZ noResZ))
      (left_of_noRes cares_versions_x86_closedV.2.2 (okRun_sound okE)))

end Brownfield.S2BX

#check @Brownfield.S2BX.cares_versions_x86_mainV
#print axioms Brownfield.S2BX.okK
#print axioms Brownfield.S2BX.okW
#print axioms Brownfield.S2BX.okE
#print axioms Brownfield.S2BX.cares_versions_x86_mainV
