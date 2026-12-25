/-
  STATUS-vir row 526 (PREDICTIONS-TARGET-LAND11): `land` (C `&&`, branches and a phi) at ONE input, a = b = 1, end to end from the
  concrete machine state `cpuU`. Every code-size fact is a closed `decide`. At free a and b they did not close by `rfl`
  (RESULTS-TARGET-LAND). The layout, the two general lemmas and the witness are row 521's, unchanged. The red came first:
  attempts/Land11Mut.lean (the byte count one short, refuted by `decide`).
-/
import Brownfield.X86Witness

namespace Brownfield
open VIRC VIRL1 VIRL2

def Cl11 : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1 base0
def Pl11 : X86.Program := S3.lower3u ilen15 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytes11 : S3.bytes Cl11 (S3.allCode Cl11 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1) = 13280 := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMain11 : S3.needW (lower2T [] (eL 1 1) []).1 ≤ layU.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTbl11 : ∀ x ∈ (lower2T [] (eL 1 1) []).2, S3.needW x.2 ≤ layU.bufN := by decide

theorem stub11 : layU.stubRet = base0 + BitVec.ofNat 64 (S3.bytes Cl11 (S3.stubHead Cl11)) := by decide

theorem hcanon11 : ∀ x i, Pl11.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm Cl11 base0 (S3.allCode Cl11 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytes11
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- **land_x86_run11.** C's `1 && 1`, from the concrete machine state `cpuU`: for every finishing source run, the answer is 1 as
`bits 32`, and the machine reaches DONE with a related result, or OVF, or a declared RES exit. Only the source run remains. -/
theorem land_x86_run11 {lay : Int → W} {m : WMem} {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eL 1 1, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if (0 : Int) < 1 ∧ (0 : Int) < 1 then 1 else 0))) ∧ ∃ mm,
      (∃ W', S3.R3 Cl11 Pl11 layU W' (X86.runP Pl11 mm cpuU) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eL 1 1) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eL 1 1) []).2 j (.run (lower2T [] (eL 1 1) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP Pl11 mm cpuU)) :=
  land_x86_proved' 1 1 (by decide) (by decide) (by decide) (by decide) (lay := lay) (m := m) (ilen := ilen15)
    (base := base0) (C := Cl11) (P := Pl11) (L := layU) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by rw [bytes11]; decide)
    needMain11 needTbl11 layU_ok hcanon11 retc stub11 (driverCall_u m) rip_u hs hev

end Brownfield

#check @Brownfield.land_x86_run11
#print axioms Brownfield.bytes11
#print axioms Brownfield.land_x86_run11
