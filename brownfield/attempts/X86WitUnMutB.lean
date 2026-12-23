-- MUTANT (row 744 step 4, GU3 red 7): X86WitUn with bytesUm_lt bound 2 ^ 40 -> 2 ^ 16 (the small decide)
/-
  STATUS-vir row 744 step 4 (PREDICTIONS-HARDENED-GS-4): CLOSED applications of sudo's unescape family (CVE-2021-3156, D6:
  arguments packed in one region) through the x86 edge: `unesc_x86`, `unesc_x86_vT`, `unesc_item5_x86`, `unesc_x86_of_gen`,
  `unesc_p1_x86_value`, `unesc_m2_x86`, `unesc_m2_x86_value`. The seven statements order their regions (packed args fr
  first, output ua second) and driver arguments exactly as strlcpy does, so X86WitSt's machine `cpuSt` / `driverCall_st` and
  X86WitSf's store, `regionSc` and `laySc` serve them: fr = p0Z holds "a" packed as ONE argument (Lf = 2, zs = [1], k = 1),
  ua = pbSc is the 16-cell zero region, size = 4. New here:
  - the source facts (bf-569's forms: `Seg` and `NoBug` unfolded by their equations, the rest by `decide`);
  - the code facts for the three terms at ilen15 and base0 — p2 `eTyU 4 1`, p1 `eTyUp 4 1`, m2 `eTyM 4` (exact counts
    872,780 / 429,671 / 227,999 bytes, then the bounds: card big-decide-split);
  - the three source runs (`run₂` returns at 199 / 125 / 71, bf-568); the seven `example`s (item5 at both runs);
  - per term, the closed application, the walk from the word run's start and the main side.
  The red is attempts/X86WitUnMutB.lean (`bytesUm_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitSt
import Brownfield.S2B.X86Uv
import Brownfield.S2B.X86Up
import Brownfield.S2B.X86Gen
import Brownfield.S2B.Item5X86Up
import Brownfield.S2B.X86Mv
import Brownfield.S2B.X86MvV

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.SD (Seg joinS)
open Brownfield.SU (allU)
open Brownfield.SP1 (NoBug)

/-! ### the source facts at size = 4, k = 1, zs = [1], L = 1 -/

theorem segUn : Seg p0Z 2 fnZ 0 [1] := by
  simp only [Seg]
  exact ⟨by decide, by decide, hzeroZ, fun j h0 h1 => by
    have hj : j = 0 := by omega
    subst hj
    decide, trivial⟩

theorem noBugUn : NoBug p0Z fnZ 0 [1] := by
  simp only [NoBug]
  exact ⟨by decide, trivial⟩

theorem sdUn : (joinS p0Z fnZ 0 [1]).length ≤ (BitVec.ofInt 64 4).toNat := by decide
theorem uUm : ((allU p0Z fnZ 1).length : Int) + 1 ≤ ((16 : Nat) : Int) := by decide
theorem zcUm : ∃ k : Int, 0 ≤ k ∧ k < ((2 : Nat) : Int) ∧ BitVec.ofInt 8 (fnZ (p0Z + k)) = 0 ∧ k + 1 ≤ ((16 : Nat) : Int) :=
  ⟨1, by decide, by decide, hzeroZ, by decide⟩
theorem kUn : (BitVec.ofInt 64 1).toNat = ([1] : List Int).length := by decide
theorem neUn : ([1] : List Int) ≠ [] := by decide
theorem szUn : (BitVec.ofInt 64 4).toNat ≤ 16 := by decide
theorem kRUn : inRange 1 = true := by decide

/-! ### the code facts: p2 `eTyU 4 1` (Un), p1 `eTyUp 4 1` (Up), m2 `eTyM 4` (Um) -/

def CUn : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γu (eTyU 4 1) []).2 (lower2T Γu (eTyU 4 1) []).1 base0
def PUn : X86.Program := S3.lower3u ilen15 (lower2T Γu (eTyU 4 1) []).2 (lower2T Γu (eTyU 4 1) []).1 base0
def CUp : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γp (eTyUp 4 1) []).2 (lower2T Γp (eTyUp 4 1) []).1 base0
def PUp : X86.Program := S3.lower3u ilen15 (lower2T Γp (eTyUp 4 1) []).2 (lower2T Γp (eTyUp 4 1) []).1 base0
def CUm : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γm (eTyM 4) []).2 (lower2T Γm (eTyM 4) []).1 base0
def PUm : X86.Program := S3.lower3u ilen15 (lower2T Γm (eTyM 4) []).2 (lower2T Γm (eTyM 4) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesUn_eq : S3.bytes CUn (S3.allCode CUn (lower2T Γu (eTyU 4 1) []).2 (lower2T Γu (eTyU 4 1) []).1) = 872780 := by
  decide +kernel

theorem bytesUn_lt : S3.bytes CUn (S3.allCode CUn (lower2T Γu (eTyU 4 1) []).2 (lower2T Γu (eTyU 4 1) []).1) < 2 ^ 40 := by
  rw [bytesUn_eq]; decide

theorem hbytesUn : S3.bytes CUn (S3.allCode CUn (lower2T Γu (eTyU 4 1) []).2 (lower2T Γu (eTyU 4 1) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesUn_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesUp_eq : S3.bytes CUp (S3.allCode CUp (lower2T Γp (eTyUp 4 1) []).2 (lower2T Γp (eTyUp 4 1) []).1) = 429671 := by
  decide +kernel

theorem bytesUp_lt : S3.bytes CUp (S3.allCode CUp (lower2T Γp (eTyUp 4 1) []).2 (lower2T Γp (eTyUp 4 1) []).1) < 2 ^ 40 := by
  rw [bytesUp_eq]; decide

theorem hbytesUp : S3.bytes CUp (S3.allCode CUp (lower2T Γp (eTyUp 4 1) []).2 (lower2T Γp (eTyUp 4 1) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesUp_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesUm_eq : S3.bytes CUm (S3.allCode CUm (lower2T Γm (eTyM 4) []).2 (lower2T Γm (eTyM 4) []).1) = 227999 := by
  decide +kernel

theorem bytesUm_lt : S3.bytes CUm (S3.allCode CUm (lower2T Γm (eTyM 4) []).2 (lower2T Γm (eTyM 4) []).1) < 2 ^ 16 := by
  rw [bytesUm_eq]; decide

theorem hbytesUm : S3.bytes CUm (S3.allCode CUm (lower2T Γm (eTyM 4) []).2 (lower2T Γm (eTyM 4) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesUm_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainUn : S3.needW (lower2T Γu (eTyU 4 1) []).1 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblUn : ∀ x ∈ (lower2T Γu (eTyU 4 1) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainUp : S3.needW (lower2T Γp (eTyUp 4 1) []).1 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblUp : ∀ x ∈ (lower2T Γp (eTyUp 4 1) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainUm : S3.needW (lower2T Γm (eTyM 4) []).1 ≤ laySc.bufN := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblUm : ∀ x ∈ (lower2T Γm (eTyM 4) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubUn : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUn (S3.stubHead CUn)) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubUp : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUp (S3.stubHead CUp)) := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubUm : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUm (S3.stubHead CUm)) := by decide +kernel

theorem hcanonUn : ∀ x i, PUn.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CUn base0 (S3.allCode CUn (lower2T Γu (eTyU 4 1) []).2 (lower2T Γu (eTyU 4 1) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesUn_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem hcanonUp : ∀ x i, PUp.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CUp base0 (S3.allCode CUp (lower2T Γp (eTyUp 4 1) []).2 (lower2T Γp (eTyUp 4 1) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesUp_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem hcanonUm : ∀ x i, PUm.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CUm base0 (S3.allCode CUm (lower2T Γm (eTyM 4) []).2 (lower2T Γm (eTyM 4) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesUm_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the three source runs' finishes by evaluation -/

def cUn : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyU 4 1), σSc ⊎ Store.empty)
def cUp : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyUp 4 1), σSc ⊎ Store.empty)
def cUm : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyM 4), σSc ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NUn : Nat := 1000

def aUn : Atom₂ := match (run₂ NUn cUn).1 with
  | .ret a => a
  | _ => .var 0
def aUp : Atom₂ := match (run₂ NUn cUp).1 with
  | .ret a => a
  | _ => .var 0
def aUm : Atom₂ := match (run₂ NUn cUm).1 with
  | .ret a => a
  | _ => .var 0

def wUn : Atom₂ := (Atom.eval aUn).getD (.var 0)
def wUp : Atom₂ := (Atom.eval aUp).getD (.var 0)
def wUm : Atom₂ := (Atom.eval aUm).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rUn_eq : run₂ NUn cUn = (.ret aUn, (run₂ NUn cUn).2) := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rUp_eq : run₂ NUn cUp = (.ret aUp, (run₂ NUn cUp).2) := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rUm_eq : run₂ NUn cUm = (.ret aUm, (run₂ NUn cUm).2) := rfl

theorem stepsUn : Steps₂ cUn (.ret aUn, (run₂ NUn cUn).2) := by
  have h := run₂_steps NUn cUn
  rw [rUn_eq] at h
  exact h
theorem stepsUp : Steps₂ cUp (.ret aUp, (run₂ NUn cUp).2) := by
  have h := run₂_steps NUn cUp
  rw [rUp_eq] at h
  exact h
theorem stepsUm : Steps₂ cUm (.ret aUm, (run₂ NUn cUm).2) := by
  have h := run₂_steps NUn cUm
  rw [rUm_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evUn : Atom.eval aUn = some wUn := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evUp : Atom.eval aUp = some wUp := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evUm : Atom.eval aUm = some wUm := rfl

/-! ### the seven theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/

example := unesc_x86 pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn σSc Store.empty regionSc dSc wfScu plScu
  clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUn) (p := PUn) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUn needMainUn needTblUn laySc_ok hcanonUn retcSc stubUn (cpu := cpuSt) driverCall_st
  rfl hliveSc aUn (run₂ NUn cUn).2 wUn stepsUn evUn

example := unesc_x86_vT pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn sdUn σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUn) (p := PUn) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUn needMainUn needTblUn laySc_ok hcanonUn retcSc stubUn (cpu := cpuSt) driverCall_st
  rfl hliveSc aUn (run₂ NUn cUn).2 wUn stepsUn evUn

example := unesc_x86_of_gen pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUn) (p := PUn) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUn needMainUn needTblUn laySc_ok hcanonUn retcSc stubUn (cpu := cpuSt) driverCall_st
  rfl hliveSc aUn (run₂ NUn cUn).2 wUn stepsUn evUn

example := unesc_p1_x86_value pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn noBugUn sdUn σSc Store.empty
  regionSc dSc wfScu plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUp) (p := PUp) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUp needMainUp needTblUp laySc_ok hcanonUp retcSc stubUp (cpu := cpuSt) driverCall_st
  rfl hliveSc aUp (run₂ NUn cUp).2 wUp stepsUp evUp

example :=
  have h := unesc_item5_x86 pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn noBugUn sdUn σSc Store.empty
    regionSc dSc wfScu plScu clScu hsRSc hbRSc rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUp needMainUp needTblUp laySc_ok
    hcanonUp retcSc stubUp driverCall_st rfl hliveSc rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUn needMainUn needTblUn
    laySc_ok hcanonUn retcSc stubUn driverCall_st rfl hliveSc
    (ilen₁ := ilen15) (base₁ := base0) (C₁ := CUp) (p₁ := PUp) (Ly₁ := laySc) (cpu₁ := cpuSt)
    (ilen₂ := ilen15) (base₂ := base0) (C₂ := CUn) (p₂ := PUn) (Ly₂ := laySc) (cpu₂ := cpuSt)
  And.intro (h.1 aUp (run₂ NUn cUp).2 wUp stepsUp evUp) (h.2 aUn (run₂ NUn cUn).2 wUn stepsUn evUn)

example := unesc_m2_x86 pbSc p0Z 4 16 2 gSc fnZ hdsRSt zcUm σSc Store.empty regionSc dSc wfScu plScu clScu hsRSc hbRSc
  (ilen := ilen15) (base := base0) (C := CUm) (p := PUm) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUm
  needMainUm needTblUm laySc_ok hcanonUm retcSc stubUm (cpu := cpuSt) driverCall_st rfl hliveSc aUm (run₂ NUn cUm).2 wUm
  stepsUm evUm

example := unesc_m2_x86_value pbSc p0Z 4 16 2 gSc fnZ hdsRSt 1 hz0Z hzLZ hzeroZ hnzZ uUm σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUm) (p := PUm) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUm needMainUm needTblUm laySc_ok hcanonUm retcSc stubUm (cpu := cpuSt) driverCall_st
  rfl hliveSc aUm (run₂ NUn cUm).2 wUm stepsUm evUm

/-! ### per term: the closed application, the walk from the word run's start, the main side -/

def unesc_x86_closedUn :=
  unesc_x86 pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn σSc Store.empty regionSc dSc wfScu plScu
    clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUn) (p := PUn) (Ly := laySc) rfl rfl
    (fun _ => (by decide : 1 ≤ 15)) hbytesUn needMainUn needTblUn laySc_ok hcanonUn retcSc stubUn (cpu := cpuSt) driverCall_st
    rfl hliveSc aUn (run₂ NUn cUn).2 wUn stepsUn evUn

def unesc_p1_x86_value_closedUp :=
  unesc_p1_x86_value pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn noBugUn sdUn σSc Store.empty
    regionSc dSc wfScu plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUp) (p := PUp) (Ly := laySc) rfl rfl
    (fun _ => (by decide : 1 ≤ 15)) hbytesUp needMainUp needTblUp laySc_ok hcanonUp retcSc stubUp (cpu := cpuSt) driverCall_st
    rfl hliveSc aUp (run₂ NUn cUp).2 wUp stepsUp evUp

def unesc_m2_x86_closedUm :=
  unesc_m2_x86 pbSc p0Z 4 16 2 gSc fnZ hdsRSt zcUm σSc Store.empty regionSc dSc wfScu plScu clScu hsRSc hbRSc
    (ilen := ilen15) (base := base0) (C := CUm) (p := PUm) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesUm
    needMainUm needTblUm laySc_ok hcanonUm retcSc stubUm (cpu := cpuSt) driverCall_st rfl hliveSc aUm (run₂ NUn cUm).2 wUm
    stepsUm evUm

def s0Un : WSt × WMem := (.run (lower2T Γu (eTyU 4 1) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))
def s0Up : WSt × WMem := (.run (lower2T Γp (eTyUp 4 1) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))
def s0Um : WSt × WMem := (.run (lower2T Γm (eTyM 4) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okUn : okRun laySc (lower2T Γu (eTyU 4 1) []).2 2000 s0Un = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem okUp : okRun laySc (lower2T Γp (eTyUp 4 1) []).2 2000 s0Up = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem okUm : okRun laySc (lower2T Γm (eTyM 4) []).2 2000 s0Um = true := by decide +kernel

/-- **unesc_x86_mainUn.** p2's (the shipped fix's) x86 run at "a" reaches `done`, words VRel-related to its value. -/
def unesc_x86_mainUn := left_of_noRes unesc_x86_closedUn (okRun_sound okUn)
/-- **unesc_p1_x86_value_mainUp.** p1's x86 run at "a" (off the bug) reaches `done`, words VRel-related to vT. -/
def unesc_p1_x86_value_mainUp := left_of_noRes unesc_p1_x86_value_closedUp (okRun_sound okUp)
/-- **unesc_m2_x86_mainUm.** m2's x86 run at "a" reaches `done`, words VRel-related to its result. -/
def unesc_m2_x86_mainUm := left_of_noRes unesc_m2_x86_closedUm (okRun_sound okUm)

end Brownfield.S2BX

#check @Brownfield.S2BX.unesc_x86_mainUn
#check @Brownfield.S2BX.unesc_p1_x86_value_mainUp
#check @Brownfield.S2BX.unesc_m2_x86_mainUm
#print axioms Brownfield.S2BX.segUn
#print axioms Brownfield.S2BX.noBugUn
#print axioms Brownfield.S2BX.bytesUn_eq
#print axioms Brownfield.S2BX.bytesUp_eq
#print axioms Brownfield.S2BX.bytesUm_eq
#print axioms Brownfield.S2BX.unesc_x86_mainUn
#print axioms Brownfield.S2BX.unesc_p1_x86_value_mainUp
#print axioms Brownfield.S2BX.unesc_m2_x86_mainUm
