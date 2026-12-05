-- MUTANT (row 744 step 3, GT3 red 6): X86WitAd with bytesAd_lt bound 2 ^ 40 -> 2 ^ 16 (the small decide)
/-
  STATUS-vir row 744 step 3 (PREDICTIONS-HARDENED-GS-3): a CLOSED witness of `adler_x86` (row 588), zlib adler32_z through
  the x86 edge, at adler = 1 and len = 2 on row 725's buffer "a" (X86WitZv's σZ: bytes 97, 0 at p0Z, L = 2). Reused from
  X86WitZv: the store, `regionZ`, `layZ`, `cpuZ` and `driverCall_z` (adler's arguments are [scaleLay b, L], X86WitZv's
  exactly). New here: the source facts (`hb0` is vacuous at len = 2); the code facts for eTyA 1 2 at ilen15 and base0 (an exact
  count, 849,711 bytes, then the bound: card big-decide-split); the source run's finish by `run₂` (it returns at step 190 with
  bits 12,845,154 = Adler-32 of [97, 0] from 1, bf-564); the `example`; the closed application, the walk (`okAd`) and the main
  side. The red is attempts/X86WitAdMutB.lean (`bytesAd_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitZv
import Brownfield.S2B.X86Av
import Brownfield.S2B.WRunOk

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-! ### the source facts at adler = 1, len = L = 2 -/

theorem haRAd : inRange 1 = true := by decide
theorem hlRAd : inRange ((2 : Nat) : Int) = true := by decide
theorem hlenAd : (2 : Nat) < 2 ^ 64 := by decide
theorem hLAd : (2 : Nat) ≤ 2 := by decide
theorem hb0Ad : (2 : Nat) = 1 → (BitVec.ofInt 64 1).toNat / 65536 % 65536 < 65521 := fun h => absurd h (by decide)

/-! ### the code facts for eTyA 1 2 at ilen15 and base0 -/

def CAd : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2 (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1 base0
def PAd : X86.Program :=
  S3.lower3u ilen15 (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2 (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesAd_eq : S3.bytes CAd (S3.allCode CAd (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2
    (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1) = 849711 := by
  decide +kernel

theorem bytesAd_lt : S3.bytes CAd (S3.allCode CAd (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2
    (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1) < 2 ^ 16 := by
  rw [bytesAd_eq]; decide

theorem hbytesAd : S3.bytes CAd (S3.allCode CAd (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2
    (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesAd_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainAd : S3.needW (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1 ≤ layZ.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblAd : ∀ x ∈ (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2, S3.needW x.2 ≤ layZ.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubAd : layZ.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CAd (S3.stubHead CAd)) := by decide +kernel

theorem hcanonAd : ∀ x i, PAd.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CAd base0 (S3.allCode CAd (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2
      (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesAd_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the source run's finish by evaluation -/

def cAd : Config := (instL 0 [.const (.cap p0Z)] (eTyA 1 ((2 : Nat) : Int)), σZ ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NAd : Nat := 1000

def aAd : Atom₂ := match (run₂ NAd cAd).1 with
  | .ret a => a
  | _ => .var 0

def wAd : Atom₂ := (Atom.eval aAd).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rAd_eq : run₂ NAd cAd = (.ret aAd, (run₂ NAd cAd).2) := rfl

theorem stepsAd : Steps₂ cAd (.ret aAd, (run₂ NAd cAd).2) := by
  have h := run₂_steps NAd cAd
  rw [rAd_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evAd : Atom.eval aAd = some wAd := rfl

/-! ### the theorem at every closed argument (harness/headline_apps.py reads a library `example`) -/

example := adler_x86 1 p0Z 2 2 fnZ haRAd hlRAd hlenAd hLAd hb0Ad σZ Store.empty regionZ dZ wfZu plZu clZu hnRZ
  (ilen := ilen15) (base := base0) (C := CAd) (p := PAd) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesAd
  needMainAd needTblAd layZ_ok hcanonAd retcZ stubAd (cpu := cpuZ) driverCall_z rfl hliveZ aAd (run₂ NAd cAd).2 wAd
  stepsAd evAd

/-- **adler_x86_closedAd.** `adler_x86` at adler = 1, len = 2 on "a", at the source run's finish: no hypothesis. -/
def adler_x86_closedAd :=
  adler_x86 1 p0Z 2 2 fnZ haRAd hlRAd hlenAd hLAd hb0Ad σZ Store.empty regionZ dZ wfZu plZu clZu hnRZ
    (ilen := ilen15) (base := base0) (C := CAd) (p := PAd) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesAd
    needMainAd needTblAd layZ_ok hcanonAd retcZ stubAd (cpu := cpuZ) driverCall_z rfl hliveZ aAd (run₂ NAd cAd).2 wAd
    stepsAd evAd

/-! ### the main side: the word run from its start state has no reason to return RES -/

def s0Ad : WSt × WMem := (.run (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okAd : okRun layZ (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2 2000 s0Ad = true := by decide +kernel

/-- **adler_x86_mainAd.** The main side: adler32_z's x86 run reaches `done`, with words VRel-related to the Adler-32 value. -/
def adler_x86_mainAd := left_of_noRes adler_x86_closedAd (okRun_sound okAd)

end Brownfield.S2BX

#check @Brownfield.S2BX.adler_x86_mainAd
#print axioms Brownfield.S2BX.bytesAd_eq
#print axioms Brownfield.S2BX.stubAd
#print axioms Brownfield.S2BX.okAd
#print axioms Brownfield.S2BX.adler_x86_closedAd
#print axioms Brownfield.S2BX.adler_x86_mainAd
