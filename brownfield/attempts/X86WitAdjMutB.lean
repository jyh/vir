-- MUTANT (row 748, AJ-3 red): X86WitAdj with bytesAdj_lt's bound 2 ^ 40 -> 2 ^ 16
/-
  [row 748, PREDICTIONS-HARDENED-AJ-3: GENERATED from X86WitAd.lean's code-fact, run, example and main-side sections by
  tools/mk_adler_wit_j.py]
  A CLOSED application of the HARDENED adler32_z (row 748: `adler_x86j`, its plain twin plus the byte premise `hbyte`) at row
  589's input: adler = 1, buf "a" at p0Z (len = L = 2), on X86WitAd's machine. Reused by import: X86WitAd's source facts (`haRAd`
  … `hb0Ad`) and X86WitZv's machine, and X86WitZj's `hbyteZ` (the two cells 97 and 0). Re-derived here for the hardened term
  `eTyAj 1 2`: the code facts (an exact count, 973,681 bytes by the probe bf-632, then the bound), the source run (NAd's 1000 steps), the
  `example`, the closed application, the walk (fuel 2000) and the main side. The red is attempts/X86WitAdjMutB.lean
  (`bytesAdj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitAd
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Avj

namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.S2BX

/-! ### the code facts for eTyAj 1 2 at ilen15 and base0 -/

def CAdj : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2 (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1 base0
def PAdj : X86.Program :=
  S3.lower3u ilen15 (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2 (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesAdj_eq : S3.bytes CAdj (S3.allCode CAdj (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2
    (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) = 973681 := by
  decide +kernel

theorem bytesAdj_lt : S3.bytes CAdj (S3.allCode CAdj (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2
    (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) < 2 ^ 16 := by
  rw [bytesAdj_eq]; decide

theorem hbytesAdj : S3.bytes CAdj (S3.allCode CAdj (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2
    (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesAdj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainAdj : S3.needW (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1 ≤ layZ.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblAdj : ∀ x ∈ (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2, S3.needW x.2 ≤ layZ.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubAdj : layZ.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CAdj (S3.stubHead CAdj)) := by decide +kernel

theorem hcanonAdj : ∀ x i, PAdj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CAdj base0 (S3.allCode CAdj (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2
      (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesAdj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the source run's finish by evaluation -/

def cAdj : Config := (instL 0 [.const (.cap p0Z)] (eTyAj 1 ((2 : Nat) : Int)), σZ ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NAdj : Nat := 1000

def aAdj : Atom₂ := match (run₂ NAdj cAdj).1 with
  | .ret a => a
  | _ => .var 0

def wAdj : Atom₂ := (Atom.eval aAdj).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rAdj_eq : run₂ NAdj cAdj = (.ret aAdj, (run₂ NAdj cAdj).2) := rfl

theorem stepsAdj : Steps₂ cAdj (.ret aAdj, (run₂ NAdj cAdj).2) := by
  have h := run₂_steps NAdj cAdj
  rw [rAdj_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evAdj : Atom.eval aAdj = some wAdj := rfl

/-! ### the theorem at every closed argument (harness/headline_apps.py reads a library `example`) -/

example := adler_x86j 1 p0Z 2 2 fnZ hbyteZ haRAd hlRAd hlenAd hLAd hb0Ad σZ Store.empty regionZ dZ wfZu plZu clZu hnRZ
  (ilen := ilen15) (base := base0) (C := CAdj) (p := PAdj) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesAdj
  needMainAdj needTblAdj layZ_ok hcanonAdj retcZ stubAdj (cpu := cpuZ) driverCall_z rfl hliveZ aAdj (run₂ NAdj cAdj).2 wAdj
  stepsAdj evAdj

/-- **adler_x86j_closedAdj.** `adler_x86j` at adler = 1, len = 2 on "a", at the source run's finish: no hypothesis. -/
def adler_x86j_closedAdj :=
  adler_x86j 1 p0Z 2 2 fnZ hbyteZ haRAd hlRAd hlenAd hLAd hb0Ad σZ Store.empty regionZ dZ wfZu plZu clZu hnRZ
    (ilen := ilen15) (base := base0) (C := CAdj) (p := PAdj) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesAdj
    needMainAdj needTblAdj layZ_ok hcanonAdj retcZ stubAdj (cpu := cpuZ) driverCall_z rfl hliveZ aAdj (run₂ NAdj cAdj).2 wAdj
    stepsAdj evAdj

/-! ### the main side: the word run from its start state has no reason to return RES -/

def s0Adj : WSt × WMem := (.run (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okAdj : okRun layZ (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2 2000 s0Adj = true := by decide +kernel

/-- **adler_x86j_mainAdj.** The main side: adler32_z's x86 run reaches `done`, with words VRel-related to the Adler-32 value. -/
def adler_x86j_mainAdj := left_of_noRes adler_x86j_closedAdj (okRun_sound okAdj)

end Brownfield.S2BXJ

#check @Brownfield.S2BXJ.adler_x86j_mainAdj
#print axioms Brownfield.S2BXJ.bytesAdj_eq
#print axioms Brownfield.S2BXJ.stubAdj
#print axioms Brownfield.S2BXJ.okAdj
#print axioms Brownfield.S2BXJ.adler_x86j_closedAdj
#print axioms Brownfield.S2BXJ.adler_x86j_mainAdj
