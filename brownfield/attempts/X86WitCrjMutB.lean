-- MUTANT (row 750, CJ-3 red): X86WitCrj with bytesCrj_lt's bound 2 ^ 40 -> 2 ^ 16
/-
  [row 750, PREDICTIONS-HARDENED-CJ-3: GENERATED from X86WitCr.lean's code-fact, run, example and main-side sections by
  tools/mk_crc32_wit_j.py]
  A CLOSED application of the HARDENED crc32_z (row 750: `crc32_x86j`, its plain twin plus the byte premise `hbyte`) at row
  744's input: crc = 0, buf "a" at p0Z (len = Lb = 2) and zlib's CRC table at gTCr, on X86WitCr's machine. Reused by import:
  X86WitCr's table store, joint store, source facts (`hcrcCr` … `hbCr`), layout and machine, and X86WitZj's `hbyteZ` (the two
  cells 97 and 0). Re-derived here for the hardened term `eTyj 0 2`: the code facts (an exact count, 271,163 bytes by the probe
  bf-647, then the bound), the source run (NCr's 1000 steps), the `example`, the closed application, the walk (fuel 2000) and the
  main side. X86WitCr's second `example` (`crc32_x86_of_gen`, G's re-derivation) has no hardened twin and is not copied. The red
  is attempts/X86WitCrjMutB.lean (`bytesCrj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitCr
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Cvj

namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.S2BX

/-! ### the code facts for eTyj 0 2 at ilen15 and base0 -/

def CCrj : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γcj (eTyj 0 2) []).2 (lower2T Γcj (eTyj 0 2) []).1 base0
def PCrj : X86.Program := S3.lower3u ilen15 (lower2T Γcj (eTyj 0 2) []).2 (lower2T Γcj (eTyj 0 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesCrj_eq : S3.bytes CCrj (S3.allCode CCrj (lower2T Γcj (eTyj 0 2) []).2 (lower2T Γcj (eTyj 0 2) []).1) = 271163 := by
  decide +kernel

theorem bytesCrj_lt : S3.bytes CCrj (S3.allCode CCrj (lower2T Γcj (eTyj 0 2) []).2 (lower2T Γcj (eTyj 0 2) []).1) < 2 ^ 16 := by
  rw [bytesCrj_eq]; decide

theorem hbytesCrj : S3.bytes CCrj (S3.allCode CCrj (lower2T Γcj (eTyj 0 2) []).2 (lower2T Γcj (eTyj 0 2) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesCrj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainCrj : S3.needW (lower2T Γcj (eTyj 0 2) []).1 ≤ layCr.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblCrj : ∀ x ∈ (lower2T Γcj (eTyj 0 2) []).2, S3.needW x.2 ≤ layCr.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubCrj : layCr.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CCrj (S3.stubHead CCrj)) := by decide +kernel

theorem hcanonCrj : ∀ x i, PCrj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CCrj base0 (S3.allCode CCrj (lower2T Γcj (eTyj 0 2) []).2 (lower2T Γcj (eTyj 0 2) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesCrj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the source run's finish by evaluation -/

def cCrj : Config := (instL 0 [.const (.cap gTCr), .const (.cap p0Z)] (eTyj 0 2), σCr ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NCrj : Nat := 1000

def aCrj : Atom₂ := match (run₂ NCrj cCrj).1 with
  | .ret a => a
  | _ => .var 0

def wCrj : Atom₂ := (Atom.eval aCrj).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rCrj_eq : run₂ NCrj cCrj = (.ret aCrj, (run₂ NCrj cCrj).2) := rfl

theorem stepsCrj : Steps₂ cCrj (.ret aCrj, (run₂ NCrj cCrj).2) := by
  have h := run₂_steps NCrj cCrj
  rw [rCrj_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evCrj : Atom.eval aCrj = some wCrj := rfl

/-! ### the theorem at the closed argument (harness/headline_apps.py reads a library `example`) -/

example := crc32_x86j 0 2 gTCr p0Z 2 fnZ fgCr hbyteZ hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
  hgCr hbCr (ilen := ilen15) (base := base0) (C := CCrj) (p := PCrj) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
  hbytesCrj needMainCrj needTblCrj layCr_ok hcanonCrj retcCr stubCrj (s := cpuCr) driverCall_cr rfl hliveCr aCrj (run₂ NCrj cCrj).2
  wCrj stepsCrj evCrj

/-- **crc32_x86j_closedCrj.** `crc32_x86j` at crc = 0, len = 2 on "a" and the CRC table, at the source run's finish. -/
def crc32_x86j_closedCrj :=
  crc32_x86j 0 2 gTCr p0Z 2 fnZ fgCr hbyteZ hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
    hgCr hbCr (ilen := ilen15) (base := base0) (C := CCrj) (p := PCrj) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesCrj needMainCrj needTblCrj layCr_ok hcanonCrj retcCr stubCrj (s := cpuCr) driverCall_cr rfl hliveCr aCrj
    (run₂ NCrj cCrj).2 wCrj stepsCrj evCrj

/-! ### the main side: the word run from its start state has no reason to return RES -/

def s0Crj : WSt × WMem := (.run (lower2T Γcj (eTyj 0 2) []).1
  [scaleLay gTCr, BitVec.ofNat 64 256, scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σCr ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okCrj : okRun layCr (lower2T Γcj (eTyj 0 2) []).2 2000 s0Crj = true := by decide +kernel

/-- **crc32_x86j_mainCrj.** The main side: crc32_z's x86 run reaches `done`, with words VRel-related to the CRC-32 value. -/
def crc32_x86j_mainCrj := left_of_noRes crc32_x86j_closedCrj (okRun_sound okCrj)

end Brownfield.S2BXJ

#check @Brownfield.S2BXJ.crc32_x86j_mainCrj
#print axioms Brownfield.S2BXJ.bytesCrj_eq
#print axioms Brownfield.S2BXJ.okCrj
#print axioms Brownfield.S2BXJ.crc32_x86j_closedCrj
#print axioms Brownfield.S2BXJ.crc32_x86j_mainCrj
