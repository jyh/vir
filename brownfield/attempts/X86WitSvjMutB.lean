-- MUTANT (row 746, LJ-3 red): X86WitSvj with bytesStj_lt's bound 2 ^ 40 -> 2 ^ 16
/-
  [row 746, PREDICTIONS-HARDENED-LJ-3: GENERATED from X86WitSt.lean's code-fact, run, example and main-side sections by
  tools/mk_strlcpy_wit_j.py]
  A CLOSED application of the HARDENED strlcpy (row 746: `strlcpy_x86j`, its plain twin plus the byte premise `hbyte`) at row
  744's input: src "a" at p0Z (Ls = 2, strlen L = 1), dst the 16-cell zero region at pbSc (Ld = 16), dsize = 4, on X86WitSt's
  machine. Reused by import: X86WitSt's machine (`cpuSt`, `driverCall_st`) and source facts (`hdsRSt`, `hdsSt`), X86WitSf's
  store and layout, and X86WitZj's `hbyteZ` (the two cells 97 and 0). Re-derived here for the hardened term `eTySj 4`: the code
  facts (an exact count, 462,026 bytes by bf-620, then the bound), the source run (run₂ returns at step 118, by bf-620), the
  `example` (no `strlcpy_x86_of_gen` twin), the closed application, the walk (least fuel 130 by bf-620; 2000 given) and the main
  side. The red is attempts/X86WitSvjMutB.lean (`bytesStj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitSt
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Svj

namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.S2BX

/-! ### the code facts for eTySj 4 at ilen15 and base0 -/

def CStj : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γsj (eTySj 4) []).2 (lower2T Γsj (eTySj 4) []).1 base0
def PStj : X86.Program := S3.lower3u ilen15 (lower2T Γsj (eTySj 4) []).2 (lower2T Γsj (eTySj 4) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesStj_eq : S3.bytes CStj (S3.allCode CStj (lower2T Γsj (eTySj 4) []).2 (lower2T Γsj (eTySj 4) []).1) = 462026 := by
  decide +kernel

theorem bytesStj_lt : S3.bytes CStj (S3.allCode CStj (lower2T Γsj (eTySj 4) []).2 (lower2T Γsj (eTySj 4) []).1) < 2 ^ 16 := by
  rw [bytesStj_eq]; decide

theorem hbytesStj : S3.bytes CStj (S3.allCode CStj (lower2T Γsj (eTySj 4) []).2 (lower2T Γsj (eTySj 4) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesStj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainStj : S3.needW (lower2T Γsj (eTySj 4) []).1 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblStj : ∀ x ∈ (lower2T Γsj (eTySj 4) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubStj : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CStj (S3.stubHead CStj)) := by decide +kernel

theorem hcanonStj : ∀ x i, PStj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CStj base0 (S3.allCode CStj (lower2T Γsj (eTySj 4) []).2 (lower2T Γsj (eTySj 4) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesStj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the source facts at dsize = 4, and the source run's finish by evaluation -/


def cStj : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTySj 4), σSc ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NStj : Nat := 1000

def aStj : Atom₂ := match (run₂ NStj cStj).1 with
  | .ret a => a
  | _ => .var 0

def wStj : Atom₂ := (Atom.eval aStj).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rStj_eq : run₂ NStj cStj = (.ret aStj, (run₂ NStj cStj).2) := rfl

theorem stepsStj : Steps₂ cStj (.ret aStj, (run₂ NStj cStj).2) := by
  have h := run₂_steps NStj cStj
  rw [rStj_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evStj : Atom.eval aStj = some wStj := rfl

/-! ### the two theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/

example := strlcpy_x86j pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ hbyteZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CStj) (p := PStj) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesStj needMainStj needTblStj laySc_ok hcanonStj retcSc stubStj (cpu := cpuSt) driverCall_st
  rfl hliveSc aStj (run₂ NStj cStj).2 wStj stepsStj evStj

/-- **strlcpy_x86j_closedStj.** `strlcpy_x86j` at dsize = 4 on "a" and the zero dst, at the source run's finish: no hypothesis. -/
def strlcpy_x86j_closedStj :=
  strlcpy_x86j pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ hbyteZ σSc Store.empty regionSc dSc wfScu
    plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CStj) (p := PStj) (Ly := laySc) rfl rfl
    (fun _ => (by decide : 1 ≤ 15)) hbytesStj needMainStj needTblStj laySc_ok hcanonStj retcSc stubStj (cpu := cpuSt)
    driverCall_st rfl hliveSc aStj (run₂ NStj cStj).2 wStj stepsStj evStj

/-! ### the main side: the word run from its start state has no reason to return RES -/

def s0Stj : WSt × WMem := (.run (lower2T Γsj (eTySj 4) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okStj : okRun laySc (lower2T Γsj (eTySj 4) []).2 2000 s0Stj = true := by decide +kernel

/-- **strlcpy_x86j_mainStj.** The main side: strlcpy's x86 run reaches `done`, with words VRel-related to L = 1. -/
def strlcpy_x86j_mainStj := left_of_noRes strlcpy_x86j_closedStj (okRun_sound okStj)

end Brownfield.S2BXJ

#check @Brownfield.S2BXJ.strlcpy_x86j_mainStj
#print axioms Brownfield.S2BXJ.bytesStj_eq
#print axioms Brownfield.S2BXJ.stubStj
#print axioms Brownfield.S2BXJ.okStj
#print axioms Brownfield.S2BXJ.strlcpy_x86j_closedStj
#print axioms Brownfield.S2BXJ.strlcpy_x86j_mainStj
