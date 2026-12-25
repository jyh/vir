-- MUTANT (row 744 step 2b, GB3 red 3'): X86WitSfG with bytesSk_lt bound 2 ^ 40 -> 2 ^ 16 (the small decide)
/-
  STATUS-vir row 744 step 2 (PREDICTIONS-HARDENED-GS-2): the thin-B chain's two compiler theorems, `S3.B.compile_x86_proved`
  (S3T/Proved.lean) and `S3.B.compile_x86` (S3T/Cross3.lean), each APPLIED at a closed instance: sum_copy's typed frame-cap
  instance at n = 2 on X86WitSf's store, layout, machine and driver call. Neither had an application of its own (every qualified
  application in the tree is of s3's originals, `S3.compile_x86{,_proved}`: RESULTS-HARDENED-GS-1 ADDENDUM 1).
  - G1 `S3.B.compile_x86_proved`: the unchecked lowering (X86WitSf's code facts) with NC-P′ from `sf_noFaultP`; its first
    conjunct at the source run's finish.
  - G2 `S3.B.compile_x86`: the CHECKED lowering (`S3.ctxOf`, `S3.lower3`), whose code facts are new here (68,095 bytes, stub
    35, bf-558); no NoFaultP premise; its first conjunct at the source run's finish.
  The red is attempts/X86WitSfGMutB.lean (`bytesSk_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitSf

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB

/-! ### G1: the unchecked lowering, NC-P′ from greenF's safety half -/

/-- The ground for `S3.B.compile_x86_proved` (harness/headline_apps.py reads a library `example` that applies a listed theorem):
at every closed argument, its first conjunct at the source run's finish. -/
example := (S3.B.compile_x86_proved Γf [true, true] (eTyF 2) sfTr [.const (.cap pbSc), .const (.cap p0Z)] _ (sf_typedB 2)
  (sf_wfB 2) (sf_fnOk 2) (sf_ok2 2 (Brownfield.SR.inRange_of (by decide) (by decide))) (sf_hlen pbSc p0Z) (sf_good pbSc p0Z)
  (sf_hT 2) (envRel_cap2 hbRSc hsRSc) (loader_ok wfScu plScu clScu).1 (loader_ok wfScu plScu clScu).2
  (ilen := ilen15) (base := base0) (C := CSc) (p := PSc) (L := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesSc
  needMainSc needTblSc laySc_ok hcanonSc retcSc stubSc (s := cpuSc) driverCall_sc rfl hliveSc
  (sf_noFaultP pbSc p0Z 2 2 fnZ gSc hn1Sc hn2Sc hLSc hfSc σSc Store.empty regionSc dSc wfScu)).1
  aSc (run₂ NSc cSc).2 wSc stepsSc evSc

/-- The same closed application, named so its axioms can be printed. -/
def sfG_provedSc := (S3.B.compile_x86_proved Γf [true, true] (eTyF 2) sfTr [.const (.cap pbSc), .const (.cap p0Z)] _
  (sf_typedB 2) (sf_wfB 2) (sf_fnOk 2) (sf_ok2 2 (Brownfield.SR.inRange_of (by decide) (by decide))) (sf_hlen pbSc p0Z)
  (sf_good pbSc p0Z) (sf_hT 2) (envRel_cap2 hbRSc hsRSc) (loader_ok wfScu plScu clScu).1 (loader_ok wfScu plScu clScu).2
  (ilen := ilen15) (base := base0) (C := CSc) (p := PSc) (L := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesSc
  needMainSc needTblSc laySc_ok hcanonSc retcSc stubSc (s := cpuSc) driverCall_sc rfl hliveSc
  (sf_noFaultP pbSc p0Z 2 2 fnZ gSc hn1Sc hn2Sc hLSc hfSc σSc Store.empty regionSc dSc wfScu)).1
  aSc (run₂ NSc cSc).2 wSc stepsSc evSc

/-! ### G2: the checked lowering's code facts for eTyF 2 at ilen15 and base0 -/

def CSk : S3.Ctx3 := S3.ctxOf ilen15 (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1 base0
def PSk : X86.Program := S3.lower3 ilen15 (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesSk_eq : S3.bytes CSk (S3.allCode CSk (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1) = 68095 := by
  decide +kernel

theorem bytesSk_lt : S3.bytes CSk (S3.allCode CSk (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1) < 2 ^ 16 := by
  rw [bytesSk_eq]; decide

theorem hbytesSk : S3.bytes CSk (S3.allCode CSk (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesSk_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubSk : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CSk (S3.stubHead CSk)) := by decide

theorem hcanonSk : ∀ x i, PSk.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CSk base0 (S3.allCode CSk (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesSk_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- The ground for `S3.B.compile_x86`: at every closed argument (the checked lowering), its first conjunct at the source run's
finish. -/
example := (S3.B.compile_x86 Γf [true, true] (eTyF 2) sfTr [.const (.cap pbSc), .const (.cap p0Z)] _ (sf_typedB 2)
  (sf_wfB 2) (sf_fnOk 2) (sf_ok2 2 (Brownfield.SR.inRange_of (by decide) (by decide))) (sf_hlen pbSc p0Z) (sf_good pbSc p0Z)
  (sf_hT 2) (envRel_cap2 hbRSc hsRSc) (loader_ok wfScu plScu clScu).1 (loader_ok wfScu plScu clScu).2
  (ilen := ilen15) (base := base0) (C := CSk) (p := PSk) (L := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesSk
  needMainSc needTblSc laySc_ok hcanonSk retcSc stubSk (s := cpuSc) driverCall_sc rfl hliveSc).1
  aSc (run₂ NSc cSc).2 wSc stepsSc evSc

/-- The same closed application, named so its axioms can be printed. -/
def sfG_checkedSc := (S3.B.compile_x86 Γf [true, true] (eTyF 2) sfTr [.const (.cap pbSc), .const (.cap p0Z)] _ (sf_typedB 2)
  (sf_wfB 2) (sf_fnOk 2) (sf_ok2 2 (Brownfield.SR.inRange_of (by decide) (by decide))) (sf_hlen pbSc p0Z) (sf_good pbSc p0Z)
  (sf_hT 2) (envRel_cap2 hbRSc hsRSc) (loader_ok wfScu plScu clScu).1 (loader_ok wfScu plScu clScu).2
  (ilen := ilen15) (base := base0) (C := CSk) (p := PSk) (L := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesSk
  needMainSc needTblSc laySc_ok hcanonSk retcSc stubSk (s := cpuSc) driverCall_sc rfl hliveSc).1
  aSc (run₂ NSc cSc).2 wSc stepsSc evSc

end Brownfield.S2BX

#print axioms Brownfield.S2BX.sfG_provedSc
#print axioms Brownfield.S2BX.sfG_checkedSc
#print axioms Brownfield.S2BX.bytesSk_eq
#print axioms Brownfield.S2BX.bytesSk_lt
#print axioms Brownfield.S2BX.stubSk
#print axioms Brownfield.S2BX.hcanonSk
