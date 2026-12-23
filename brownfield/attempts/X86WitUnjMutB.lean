-- MUTANT (row 745, WUJ-1 red): X86WitUnj with bytesUmj_lt's bound 2 ^ 40 -> 2 ^ 16
/-
  [row 745, PREDICTIONS-HARDENED-WUJ-1: GENERATED from X86WitUn.lean's code-fact, run, example and main-side sections by
  tools/mk_unesc_wit_j.py]
  CLOSED applications of the HARDENED sudo family (row 745: each theorem its plain twin plus the byte premise `hbyte`) at row
  744's input: fr = p0Z holds "a" packed as one argument (Lf = 2, zs = [1], k = 1), ua = pbSc the 16-cell zero region, size = 4,
  on X86WitSt's machine. Reused by import: X86WitUn's source facts and X86WitSf's store/layout, and X86WitZj's `hbyteZ` (the two
  cells 97 and 0). Re-derived here for the hardened terms (p2 `eTyUj 4 1`, p1 `eTyUpj 4 1`, m2 `eTyMj 4`): the code facts (exact
  byte counts 905,676 / 453,625 / 249,855 by bf-609), the source runs (run₂ returns at 207 / 133 / 79), six `example`s (no
  `unesc_x86_of_gen` twin), per term the closed application, the walk (least fuel 225 / 151 / 96; 2000 given) and the main side.
  The red is attempts/X86WitUnjMutB.lean (`bytesUmj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitUn
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Uj
import Brownfield.S2B.X86Upj
import Brownfield.S2B.Item5X86Upj
import Brownfield.S2B.X86Mj
import Brownfield.S2B.X86MjV

namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.SD (Seg joinS)
open Brownfield.SU (allU)
open Brownfield.SP1 (NoBug)
open Brownfield.S2BX

/-! ### the code facts: p2 `eTyUj 4 1` (Un), p1 `eTyUpj 4 1` (Up), m2 `eTyMj 4` (Um) -/

def CUnj : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γuj (eTyUj 4 1) []).2 (lower2T Γuj (eTyUj 4 1) []).1 base0
def PUnj : X86.Program := S3.lower3u ilen15 (lower2T Γuj (eTyUj 4 1) []).2 (lower2T Γuj (eTyUj 4 1) []).1 base0
def CUpj : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γpj (eTyUpj 4 1) []).2 (lower2T Γpj (eTyUpj 4 1) []).1 base0
def PUpj : X86.Program := S3.lower3u ilen15 (lower2T Γpj (eTyUpj 4 1) []).2 (lower2T Γpj (eTyUpj 4 1) []).1 base0
def CUmj : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γmj (eTyMj 4) []).2 (lower2T Γmj (eTyMj 4) []).1 base0
def PUmj : X86.Program := S3.lower3u ilen15 (lower2T Γmj (eTyMj 4) []).2 (lower2T Γmj (eTyMj 4) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesUnj_eq : S3.bytes CUnj (S3.allCode CUnj (lower2T Γuj (eTyUj 4 1) []).2 (lower2T Γuj (eTyUj 4 1) []).1) = 905676 := by
  decide +kernel

theorem bytesUnj_lt : S3.bytes CUnj (S3.allCode CUnj (lower2T Γuj (eTyUj 4 1) []).2 (lower2T Γuj (eTyUj 4 1) []).1) < 2 ^ 40 := by
  rw [bytesUnj_eq]; decide

theorem hbytesUnj : S3.bytes CUnj (S3.allCode CUnj (lower2T Γuj (eTyUj 4 1) []).2 (lower2T Γuj (eTyUj 4 1) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesUnj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesUpj_eq : S3.bytes CUpj (S3.allCode CUpj (lower2T Γpj (eTyUpj 4 1) []).2 (lower2T Γpj (eTyUpj 4 1) []).1) = 453625 := by
  decide +kernel

theorem bytesUpj_lt : S3.bytes CUpj (S3.allCode CUpj (lower2T Γpj (eTyUpj 4 1) []).2 (lower2T Γpj (eTyUpj 4 1) []).1) < 2 ^ 40 := by
  rw [bytesUpj_eq]; decide

theorem hbytesUpj : S3.bytes CUpj (S3.allCode CUpj (lower2T Γpj (eTyUpj 4 1) []).2 (lower2T Γpj (eTyUpj 4 1) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesUpj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesUmj_eq : S3.bytes CUmj (S3.allCode CUmj (lower2T Γmj (eTyMj 4) []).2 (lower2T Γmj (eTyMj 4) []).1) = 249855 := by
  decide +kernel

theorem bytesUmj_lt : S3.bytes CUmj (S3.allCode CUmj (lower2T Γmj (eTyMj 4) []).2 (lower2T Γmj (eTyMj 4) []).1) < 2 ^ 16 := by
  rw [bytesUmj_eq]; decide

theorem hbytesUmj : S3.bytes CUmj (S3.allCode CUmj (lower2T Γmj (eTyMj 4) []).2 (lower2T Γmj (eTyMj 4) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesUmj_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainUnj : S3.needW (lower2T Γuj (eTyUj 4 1) []).1 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblUnj : ∀ x ∈ (lower2T Γuj (eTyUj 4 1) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainUpj : S3.needW (lower2T Γpj (eTyUpj 4 1) []).1 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblUpj : ∀ x ∈ (lower2T Γpj (eTyUpj 4 1) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainUmj : S3.needW (lower2T Γmj (eTyMj 4) []).1 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblUmj : ∀ x ∈ (lower2T Γmj (eTyMj 4) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubUnj : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUnj (S3.stubHead CUnj)) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubUpj : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUpj (S3.stubHead CUpj)) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubUmj : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUmj (S3.stubHead CUmj)) := by decide +kernel

theorem hcanonUnj : ∀ x i, PUnj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CUnj base0 (S3.allCode CUnj (lower2T Γuj (eTyUj 4 1) []).2 (lower2T Γuj (eTyUj 4 1) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesUnj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem hcanonUpj : ∀ x i, PUpj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CUpj base0 (S3.allCode CUpj (lower2T Γpj (eTyUpj 4 1) []).2 (lower2T Γpj (eTyUpj 4 1) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesUpj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem hcanonUmj : ∀ x i, PUmj.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CUmj base0 (S3.allCode CUmj (lower2T Γmj (eTyMj 4) []).2 (lower2T Γmj (eTyMj 4) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesUmj_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the three source runs' finishes by evaluation -/

def cUnj : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyUj 4 1), σSc ⊎ Store.empty)
def cUpj : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyUpj 4 1), σSc ⊎ Store.empty)
def cUmj : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyMj 4), σSc ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NUnj : Nat := 1000

def aUnj : Atom₂ := match (run₂ NUnj cUnj).1 with
  | .ret a => a
  | _ => .var 0
def aUpj : Atom₂ := match (run₂ NUnj cUpj).1 with
  | .ret a => a
  | _ => .var 0
def aUmj : Atom₂ := match (run₂ NUnj cUmj).1 with
  | .ret a => a
  | _ => .var 0

def wUnj : Atom₂ := (Atom.eval aUnj).getD (.var 0)
def wUpj : Atom₂ := (Atom.eval aUpj).getD (.var 0)
def wUmj : Atom₂ := (Atom.eval aUmj).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rUnj_eq : run₂ NUnj cUnj = (.ret aUnj, (run₂ NUnj cUnj).2) := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rUpj_eq : run₂ NUnj cUpj = (.ret aUpj, (run₂ NUnj cUpj).2) := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rUmj_eq : run₂ NUnj cUmj = (.ret aUmj, (run₂ NUnj cUmj).2) := rfl

theorem stepsUnj : Steps₂ cUnj (.ret aUnj, (run₂ NUnj cUnj).2) := by
  have h := run₂_steps NUnj cUnj
  rw [rUnj_eq] at h
  exact h
theorem stepsUpj : Steps₂ cUpj (.ret aUpj, (run₂ NUnj cUpj).2) := by
  have h := run₂_steps NUnj cUpj
  rw [rUpj_eq] at h
  exact h
theorem stepsUmj : Steps₂ cUmj (.ret aUmj, (run₂ NUnj cUmj).2) := by
  have h := run₂_steps NUnj cUmj
  rw [rUmj_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evUnj : Atom.eval aUnj = some wUnj := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evUpj : Atom.eval aUpj = some wUpj := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evUmj : Atom.eval aUmj = some wUmj := rfl

/-! ### the seven theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/

example := unesc_x86j pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn hbyteZ σSc Store.empty regionSc dSc wfScu plScu
  clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUnj) (p := PUnj) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUnj needMainUnj needTblUnj laySc_ok hcanonUnj retcSc stubUnj (cpu := cpuSt) driverCall_st
  rfl hliveSc aUnj (run₂ NUnj cUnj).2 wUnj stepsUnj evUnj

example := unesc_x86j_vT pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn sdUn hbyteZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUnj) (p := PUnj) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUnj needMainUnj needTblUnj laySc_ok hcanonUnj retcSc stubUnj (cpu := cpuSt) driverCall_st
  rfl hliveSc aUnj (run₂ NUnj cUnj).2 wUnj stepsUnj evUnj

example := unesc_p1_x86j_value pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn noBugUn sdUn hbyteZ σSc Store.empty
  regionSc dSc wfScu plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUpj) (p := PUpj) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUpj needMainUpj needTblUpj laySc_ok hcanonUpj retcSc stubUpj (cpu := cpuSt) driverCall_st
  rfl hliveSc aUpj (run₂ NUnj cUpj).2 wUpj stepsUpj evUpj

example :=
  have h := unesc_item5_x86j pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn noBugUn sdUn hbyteZ σSc Store.empty
    regionSc dSc wfScu plScu clScu hsRSc hbRSc rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUpj needMainUpj needTblUpj laySc_ok
    hcanonUpj retcSc stubUpj driverCall_st rfl hliveSc rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUnj needMainUnj needTblUnj
    laySc_ok hcanonUnj retcSc stubUnj driverCall_st rfl hliveSc
    (ilen₁ := ilen15) (base₁ := base0) (C₁ := CUpj) (p₁ := PUpj) (Ly₁ := laySc) (cpu₁ := cpuSt)
    (ilen₂ := ilen15) (base₂ := base0) (C₂ := CUnj) (p₂ := PUnj) (Ly₂ := laySc) (cpu₂ := cpuSt)
  And.intro (h.1 aUpj (run₂ NUnj cUpj).2 wUpj stepsUpj evUpj) (h.2 aUnj (run₂ NUnj cUnj).2 wUnj stepsUnj evUnj)

example := unesc_m2_x86j pbSc p0Z 4 16 2 gSc fnZ hdsRSt zcUm hbyteZ σSc Store.empty regionSc dSc wfScu plScu clScu hsRSc hbRSc
  (ilen := ilen15) (base := base0) (C := CUmj) (p := PUmj) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUmj
  needMainUmj needTblUmj laySc_ok hcanonUmj retcSc stubUmj (cpu := cpuSt) driverCall_st rfl hliveSc aUmj (run₂ NUnj cUmj).2 wUmj
  stepsUmj evUmj

example := unesc_m2_x86j_value pbSc p0Z 4 16 2 gSc fnZ hdsRSt 1 hz0Z hzLZ hzeroZ hnzZ uUm hbyteZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUmj) (p := PUmj) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUmj needMainUmj needTblUmj laySc_ok hcanonUmj retcSc stubUmj (cpu := cpuSt) driverCall_st
  rfl hliveSc aUmj (run₂ NUnj cUmj).2 wUmj stepsUmj evUmj

/-! ### per term: the closed application, the walk from the word run's start, the main side -/

def unesc_x86j_closedUnj :=
  unesc_x86j pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn hbyteZ σSc Store.empty regionSc dSc wfScu plScu
    clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUnj) (p := PUnj) (Ly := laySc) rfl rfl
    (fun _ => (by decide : 1 ≤ 15)) hbytesUnj needMainUnj needTblUnj laySc_ok hcanonUnj retcSc stubUnj (cpu := cpuSt) driverCall_st
    rfl hliveSc aUnj (run₂ NUnj cUnj).2 wUnj stepsUnj evUnj

def unesc_p1_x86j_value_closedUpj :=
  unesc_p1_x86j_value pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn noBugUn sdUn hbyteZ σSc Store.empty
    regionSc dSc wfScu plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUpj) (p := PUpj) (Ly := laySc) rfl rfl
    (fun _ => (by decide : 1 ≤ 15)) hbytesUpj needMainUpj needTblUpj laySc_ok hcanonUpj retcSc stubUpj (cpu := cpuSt) driverCall_st
    rfl hliveSc aUpj (run₂ NUnj cUpj).2 wUpj stepsUpj evUpj

def unesc_m2_x86j_closedUmj :=
  unesc_m2_x86j pbSc p0Z 4 16 2 gSc fnZ hdsRSt zcUm hbyteZ σSc Store.empty regionSc dSc wfScu plScu clScu hsRSc hbRSc
    (ilen := ilen15) (base := base0) (C := CUmj) (p := PUmj) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUmj
    needMainUmj needTblUmj laySc_ok hcanonUmj retcSc stubUmj (cpu := cpuSt) driverCall_st rfl hliveSc aUmj (run₂ NUnj cUmj).2 wUmj
    stepsUmj evUmj

def s0Unj : WSt × WMem := (.run (lower2T Γuj (eTyUj 4 1) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))
def s0Upj : WSt × WMem := (.run (lower2T Γpj (eTyUpj 4 1) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))
def s0Umj : WSt × WMem := (.run (lower2T Γmj (eTyMj 4) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okUnj : okRun laySc (lower2T Γuj (eTyUj 4 1) []).2 2000 s0Unj = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem okUpj : okRun laySc (lower2T Γpj (eTyUpj 4 1) []).2 2000 s0Upj = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem okUmj : okRun laySc (lower2T Γmj (eTyMj 4) []).2 2000 s0Umj = true := by decide +kernel

/-- **unesc_x86j_mainUnj.** p2's (the shipped fix's) x86 run at "a" reaches `done`, words VRel-related to its value. -/
def unesc_x86j_mainUnj := left_of_noRes unesc_x86j_closedUnj (okRun_sound okUnj)
/-- **unesc_p1_x86j_value_mainUpj.** p1's x86 run at "a" (off the bug) reaches `done`, words VRel-related to vT. -/
def unesc_p1_x86j_value_mainUpj := left_of_noRes unesc_p1_x86j_value_closedUpj (okRun_sound okUpj)
/-- **unesc_m2_x86j_mainUmj.** m2's x86 run at "a" reaches `done`, words VRel-related to its result. -/
def unesc_m2_x86j_mainUmj := left_of_noRes unesc_m2_x86j_closedUmj (okRun_sound okUmj)

end Brownfield.S2BXJ

#check @Brownfield.S2BXJ.unesc_x86j_mainUnj
#check @Brownfield.S2BXJ.unesc_p1_x86j_value_mainUpj
#check @Brownfield.S2BXJ.unesc_m2_x86j_mainUmj
#print axioms Brownfield.S2BXJ.bytesUnj_eq
#print axioms Brownfield.S2BXJ.bytesUpj_eq
#print axioms Brownfield.S2BXJ.bytesUmj_eq
#print axioms Brownfield.S2BXJ.unesc_x86j_mainUnj
#print axioms Brownfield.S2BXJ.unesc_p1_x86j_value_mainUpj
#print axioms Brownfield.S2BXJ.unesc_m2_x86j_mainUmj
