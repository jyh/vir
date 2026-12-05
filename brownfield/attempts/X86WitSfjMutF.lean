-- MUTANT (row 744, GS4 red 2): X86WitSfj with the no-RES walk fuel 2000 -> 10
/-
  [row 744, PREDICTIONS-HARDENED-GS-1: GENERATED from X86WitSf.lean's W4-W6 by tools/mk_sumcopy_wit_j.py; token renames only]
  A CLOSED witness of the HARDENED `sumcopy_x86j` (row 743: the plain statement with the names mapped) at X86WitSf's input
  (n = 2, the src "a", the 16-cell zero buffer). Reused from X86WitSf (imported): the store σSc, laySc, cpuSc, driverCall_sc,
  hliveSc, retcSc and the source facts. Re-derived here for eTySfj 2: the code facts, the source run, the closed application,
  the no-RES walk and the main side.
-/
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86Sfj

namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.S2BX

/-! ### W4: the code facts for eTySfj 2 at ilen15 and base0 -/

def CScj : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γsfj (eTySfj 2) []).2 (lower2T Γsfj (eTySfj 2) []).1 base0
def PScj : X86.Program := S3.lower3u ilen15 (lower2T Γsfj (eTySfj 2) []).2 (lower2T Γsfj (eTySfj 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesScj_lt : S3.bytes CScj (S3.allCode CScj (lower2T Γsfj (eTySfj 2) []).2 (lower2T Γsfj (eTySfj 2) []).1) < 2 ^ 40 := by
  decide +kernel

theorem hbytesScj : S3.bytes CScj (S3.allCode CScj (lower2T Γsfj (eTySfj 2) []).2 (lower2T Γsfj (eTySfj 2) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesScj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainScj : S3.needW (lower2T Γsfj (eTySfj 2) []).1 ≤ laySc.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblScj : ∀ x ∈ (lower2T Γsfj (eTySfj 2) []).2, S3.needW x.2 ≤ laySc.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubScj : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CScj (S3.stubHead CScj)) := by decide

theorem hcanonScj : ∀ x i, PScj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CScj base0 (S3.allCode CScj (lower2T Γsfj (eTySfj 2) []).2 (lower2T Γsfj (eTySfj 2) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesScj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### W5: the source run's finish by evaluation; the theorem at every closed argument -/

def cScj : Config := (instL 0 [.const (.cap pbSc), .const (.cap p0Z)] (eTySfj 2), σSc ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step (bf-553 measured the return step). -/
def NScj : Nat := 1000

def aScj : Atom₂ := match (run₂ NScj cScj).1 with
  | .ret a => a
  | _ => .var 0

def wScj : Atom₂ := (Atom.eval aScj).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rScj_eq : run₂ NScj cScj = (.ret aScj, (run₂ NScj cScj).2) := rfl

theorem stepsScj : Steps₂ cScj (.ret aScj, (run₂ NScj cScj).2) := by
  have h := run₂_steps NScj cScj
  rw [rScj_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evScj : Atom.eval aScj = some wScj := rfl

/-- The ground (harness/headline_apps.py reads a library `example` that applies a listed theorem): `sumcopy_x86j` itself at
every closed argument. -/
example := sumcopy_x86j pbSc p0Z 2 2 fnZ gSc hn1Sc hn2Sc hLSc hfSc σSc Store.empty regionSc dSc wfScu plScu clScu hbRSc hsRSc
  (ilen := ilen15) (base := base0) (C := CScj) (pr := PScj) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesScj
  needMainScj needTblScj laySc_ok hcanonScj retcSc stubScj (cpu := cpuSc) driverCall_sc rfl hliveSc aScj (run₂ NScj cScj).2 wScj
  stepsScj evScj

/-- **sumcopy_x86j_closedSc.** `sumcopy_x86j` at n = 2 on "a" and the zero buffer, at the source run's own finish: no
hypothesis. -/
def sumcopy_x86j_closedSc :=
  sumcopy_x86j pbSc p0Z 2 2 fnZ gSc hn1Sc hn2Sc hLSc hfSc σSc Store.empty regionSc dSc wfScu plScu clScu hbRSc hsRSc
    (ilen := ilen15) (base := base0) (C := CScj) (pr := PScj) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesScj
    needMainScj needTblScj laySc_ok hcanonScj retcSc stubScj (cpu := cpuSc) driverCall_sc rfl hliveSc aScj (run₂ NScj cScj).2 wScj
    stepsScj evScj

/-! ### W6: the main side; the word run from its start state has no reason to return RES -/

/-- The start state of the word run, as `sumcopy_x86j_closedSc`'s statement names it. -/
def s0Scj : WSt × WMem := (.run (lower2T Γsfj (eTySfj 2) []).1
  [scaleLay pbSc, BitVec.ofNat 64 16, scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σSc ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okScj : okRun laySc (lower2T Γsfj (eTySfj 2) []).2 10 s0Scj = true := by decide +kernel

/-- **sumcopy_x86j_mainSc.** The main side: sum_copy's x86 run reaches `done`, with words VRel-related to the sum. -/
def sumcopy_x86j_mainSc := left_of_noRes sumcopy_x86j_closedSc (okRun_sound okScj)

end Brownfield.S2BXJ

#check @Brownfield.S2BXJ.sumcopy_x86j_mainSc
#print axioms Brownfield.S2BXJ.okScj
#print axioms Brownfield.S2BXJ.sumcopy_x86j_closedSc
#print axioms Brownfield.S2BXJ.sumcopy_x86j_mainSc
