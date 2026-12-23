-- MUTANT (row 744 step 3, GT3 red 5): X86WitSt with the dst length argument word written as 15
/-
  STATUS-vir row 744 step 3 (PREDICTIONS-HARDENED-GS-3): a CLOSED witness of `strlcpy_x86` (row 585) and of
  `strlcpy_x86_of_gen` (the same statement re-derived from G), at dsize = 4 on X86WitSf's store: src "a" at p0Z (Ls = 2,
  strlen L = 1), dst the 16-cell zero region at pbSc (Ld = 16). Reused from X86WitSf: the store σSc and its facts, `regionSc`
  (src first, as strlcpy's statement orders it), the layout `laySc` and its live map. New here:
  - the machine `cpuSt`: X86WitSf's driver words and 18 cells, then the arguments in strlcpy's order
    [scaleLay p0Z, 2, scaleLay pbSc, 16]; its read-back facts and `driverCall_st`;
  - the code facts for eTyS 4 at ilen15 and base0 (an exact count, 448,338 bytes, then the bound: card big-decide-split);
  - the source run's finish by `run₂` (it returns at step 114 with bits 1, bf-564); the two `example`s; the closed
    application, the walk from the word run's start (`okSt`) and the main side.
  The red is attempts/X86WitStMutL.lean (the dst length argument word written as 15).
-/
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86GenCS

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-! ### the machine at strlcpy's call -/

/-- X86WitSf's driver words and 18 cells, then the four argument words at env0 in strlcpy's order. -/
def memSt : X86.Mem :=
  ((((wrCellsSc σSc (scaleLay pbSc) (wrCellsSc σSc (scaleLay p0Z) memSc0 2) 16)
    |>.writeN laySc.env0 (scaleLay p0Z) 8)
    |>.writeN (laySc.env0 + 8) (BitVec.ofNat 64 2) 8)
    |>.writeN (laySc.env0 + 16) (scaleLay pbSc) 8)
    |>.writeN (laySc.env0 + 24) (BitVec.ofNat 64 15) 8

def cpuSt : X86.Cpu :=
  { regs := { r14 := laySc.buf, rbx := laySc.cb, r12 := laySc.env0, rsp := laySc.rsp0 }, rip := base0, mem := memSt }

theorem repSt_S : ∀ i, i < 2 → cpuSt.mem.readN (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σSc ⊎ Store.empty) (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) := by
  decide +kernel

theorem repSt_B : ∀ i, i < 16 → cpuSt.mem.readN (VIRC.cellAddr (scaleLay pbSc) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σSc ⊎ Store.empty) (VIRC.cellAddr (scaleLay pbSc) (BitVec.ofNat 64 i)) := by
  decide +kernel

theorem driverCall_st :
    S3.DriverCall laySc [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] (scaleMem (σSc ⊎ Store.empty))
      cpuSt where
  stopped := by decide
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide +kernel
  cb16 := by decide +kernel
  cb24 := by decide +kernel
  rep := by
    intro a h
    rcases liveSc_eq h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact repSt_S i hi
    · exact repSt_B i hi
  words := by
    intro j hj
    match j, hj with
    | 0, _ => simp only [List.getElem_cons_zero]; decide +kernel
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 2, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 3, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by decide
  stk := by decide

/-! ### the code facts for eTyS 4 at ilen15 and base0 -/

def CSt : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1 base0
def PSt : X86.Program := S3.lower3u ilen15 (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesSt_eq : S3.bytes CSt (S3.allCode CSt (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1) = 448338 := by
  decide +kernel

theorem bytesSt_lt : S3.bytes CSt (S3.allCode CSt (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1) < 2 ^ 40 := by
  rw [bytesSt_eq]; decide

theorem hbytesSt : S3.bytes CSt (S3.allCode CSt (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesSt_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainSt : S3.needW (lower2T Γs (eTyS 4) []).1 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblSt : ∀ x ∈ (lower2T Γs (eTyS 4) []).2, S3.needW x.2 ≤ laySc.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubSt : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CSt (S3.stubHead CSt)) := by decide +kernel

theorem hcanonSt : ∀ x i, PSt.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CSt base0 (S3.allCode CSt (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesSt_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the source facts at dsize = 4, and the source run's finish by evaluation -/

theorem hdsRSt : inRange 4 = true := by decide
theorem hdsSt : (0 : Int) ≤ 4 ∧ (4 : Int) ≤ ((16 : Nat) : Int) := by decide

def cSt : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyS 4), σSc ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NSt : Nat := 1000

def aSt : Atom₂ := match (run₂ NSt cSt).1 with
  | .ret a => a
  | _ => .var 0

def wSt : Atom₂ := (Atom.eval aSt).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rSt_eq : run₂ NSt cSt = (.ret aSt, (run₂ NSt cSt).2) := rfl

theorem stepsSt : Steps₂ cSt (.ret aSt, (run₂ NSt cSt).2) := by
  have h := run₂_steps NSt cSt
  rw [rSt_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evSt : Atom.eval aSt = some wSt := rfl

/-! ### the two theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/

example := strlcpy_x86 pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CSt) (p := PSt) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesSt needMainSt needTblSt laySc_ok hcanonSt retcSc stubSt (cpu := cpuSt) driverCall_st
  rfl hliveSc aSt (run₂ NSt cSt).2 wSt stepsSt evSt

example := strlcpy_x86_of_gen pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CSt) (p := PSt) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesSt needMainSt needTblSt laySc_ok hcanonSt retcSc stubSt (cpu := cpuSt) driverCall_st
  rfl hliveSc aSt (run₂ NSt cSt).2 wSt stepsSt evSt

/-- **strlcpy_x86_closedSt.** `strlcpy_x86` at dsize = 4 on "a" and the zero dst, at the source run's finish: no hypothesis. -/
def strlcpy_x86_closedSt :=
  strlcpy_x86 pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ σSc Store.empty regionSc dSc wfScu
    plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CSt) (p := PSt) (Ly := laySc) rfl rfl
    (fun _ => (by decide : 1 ≤ 15)) hbytesSt needMainSt needTblSt laySc_ok hcanonSt retcSc stubSt (cpu := cpuSt)
    driverCall_st rfl hliveSc aSt (run₂ NSt cSt).2 wSt stepsSt evSt

/-! ### the main side: the word run from its start state has no reason to return RES -/

def s0St : WSt × WMem := (.run (lower2T Γs (eTyS 4) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okSt : okRun laySc (lower2T Γs (eTyS 4) []).2 2000 s0St = true := by decide +kernel

/-- **strlcpy_x86_mainSt.** The main side: strlcpy's x86 run reaches `done`, with words VRel-related to L = 1. -/
def strlcpy_x86_mainSt := left_of_noRes strlcpy_x86_closedSt (okRun_sound okSt)

end Brownfield.S2BX

#check @Brownfield.S2BX.strlcpy_x86_mainSt
#print axioms Brownfield.S2BX.driverCall_st
#print axioms Brownfield.S2BX.bytesSt_eq
#print axioms Brownfield.S2BX.stubSt
#print axioms Brownfield.S2BX.okSt
#print axioms Brownfield.S2BX.strlcpy_x86_closedSt
#print axioms Brownfield.S2BX.strlcpy_x86_mainSt
