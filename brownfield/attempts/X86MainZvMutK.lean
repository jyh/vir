/-
  STATUS-vir row 728 (PREDICTIONS-CARES-SIZE-X86-MAIN, object M2): X86WitZv's closed witness on the MAIN side. At the name "a"
  the word run of cares_size_fixed's table stops at KZ (measured by bf-462's #eval, then fixed here), and no state it reaches has a
  reason to return RES at `layZ` (`Brownfield.WRD.noRes_of_runWS`, the run evaluated by the kernel), so the right disjunct of
  `cares_size_x86_closedZ` is refuted: the compiled size function's machine run is R3-related to a word run that ends `done` with
  a word VRel-related to z + 2 = 3. X86WitZv.lean is not edited. THIS IS THE RED (attempts/X86MainZvMutK.lean): KZ one short.
-/
import Brownfield.S2B.X86WitZv
import Brownfield.S2B.WRunDet

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-- cares_size_fixed's code table at its typed instance. -/
def tblZ : Table := (lower2T Γz eTyZ []).2

/-- The word run's start: G's right disjunct names this state. -/
def s0Z : WSt × WMem := (.run (lower2T Γz eTyZ []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

/-- The stop index, measured (bf-462). -/
def KZ : Nat := 32

set_option maxRecDepth 200000 in
theorem stopZb : (stepW tblZ (runWS tblZ KZ s0Z)).isNone = true := by decide +kernel

theorem stopZ : stepW tblZ (runWS tblZ KZ s0Z) = none := Option.isNone_iff_eq_none.mp stopZb

set_option maxRecDepth 200000 in
theorem noResZ : ∀ j, j ≤ KZ → ¬ S3.ResWhy layZ (runWS tblZ j s0Z).1 := by decide +kernel

/-- **cares_size_x86_mainZ.** At the name "a", the compiled size function's x86 run is R3-related to a word run that ends
    `done`, with words VRel-related to z + 2 = 3: the MAIN side of `cares_size_x86_value`. No hypothesis. -/
theorem cares_size_x86_mainZ : ∃ mm ws m', S3.R3 CZ PZ layZ (.done ws, m') (X86.runP PZ mm cpuZ) ∧
    VIRC.B.VRel (lower2T Γz eTyZ []).2 scaleLay (run₂ NZ cZ).2 zvTr
      (valOf (.const (.bits .w64 (BitVec.ofInt 64 (1 + 2))) : Atom₂)) ws := by
  obtain ⟨mm, h⟩ := cares_size_x86_closedZ
  rcases h with ⟨ws, m', hR, hV⟩ | ⟨j, Wr, hW, hwhy, -⟩
  · exact ⟨mm, ws, m', hR, hV⟩
  · exact absurd hwhy (noRes_of_runWS (tbl := tblZ) (s := s0Z) stopZ noResZ j Wr hW)

end Brownfield.S2BX

#check @Brownfield.S2BX.cares_size_x86_mainZ
#print axioms Brownfield.WRD.noRes_of_runWS
#print axioms Brownfield.S2BX.stopZ
#print axioms Brownfield.S2BX.noResZ
#print axioms Brownfield.S2BX.cares_size_x86_mainZ
