/-
  STATUS-vir row 524 (PREDICTIONS-TARGET-LAND): `land` (C `&&`, row 518) on the SAME concrete layout and witness as u32_add.
  Nothing proved for u32_add is edited. What is new is land's arithmetic: 913 instructions (13,280 bytes at ilen 15), needW 8,
  and one table body needing 13. All of it was read from attempts/LandProbe.lean's log (bf-078), and the size list was written
  by a script from that log. `land_x86_run` is the end-to-end statement at the witness `cpuU`.
-/
import Brownfield.X86Witness

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- land's lowering at (a, b): the context and the program, on ilen15 and base0. -/
def Cl (a b : Int) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0
def Pl (a b : Int) : X86.Program := S3.lower3u ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0

-- bf-079: at the default limits these three facts reached maxRecDepth and the heartbeat cap. land's code is 913 instructions,
-- about 10x u32_add's 94, and the list's depth is its length. The limits are raised and BOUNDED: depth 100000, heartbeats 2,000,000.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem sizes_l (a b : Int) :
    (S3.allCode (Cl a b) (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1).map (S3.AI.size (Cl a b)) =
    [
      15, 15, 5, 15, 15, 15, 1, 15, 15, 15, 1, 15, 15, 15, 1, 15, 15, 15, 1, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 6, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 5, 5, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 6, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 5, 5, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15,
      15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 5, 5, 15, 6, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 5, 5, 15, 6, 15, 15, 15, 15, 6, 15, 5, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 6, 15, 15,
      15, 5, 15, 15, 15, 1, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 6, 15, 15, 15, 1, 15, 6, 15, 15, 15, 1] := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem bytes_l (a b : Int) :
    S3.bytes (Cl a b) (S3.allCode (Cl a b) (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1) = 13280 := by
  unfold S3.bytes
  rw [sizes_l]
  decide

theorem needMain_l (a b : Int) : S3.needW (lower2T [] (eL a b) []).1 = 8 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem needTbl_l (a b : Int) : ((lower2T [] (eL a b) []).2.all fun x => decide (S3.needW x.2 ≤ 16)) = true := rfl

theorem stubBytes_l (a b : Int) : S3.bytes (Cl a b) (S3.stubHead (Cl a b)) = 35 := rfl

/-- hcanon for land: the code lies in [base0, base0 + 13280], far below 2^47. -/
theorem hcanon_l (a b : Int)
    (hb : S3.bytes (Cl a b) (S3.allCode (Cl a b) (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1) = 13280) :
    ∀ x i, (Pl a b).at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm (Cl a b) base0 (S3.allCode (Cl a b) (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- **land_x86_concrete.** For every int32 a and b: `land_x86_proved'` on `layU`, ilen15 and base0, keeping only the caller's
state and the source run. -/
theorem land_x86_concrete (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) {lay : Int → W} {m : WMem} {s : X86.Cpu}
    (hD : S3.DriverCall layU [] m s) (hrip : s.rip = base0)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eL a b, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ ∃ mm,
      (∃ W', S3.R3 (Cl a b) (Pl a b) layU W' (X86.runP (Pl a b) mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eL a b) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eL a b) []).2 j (.run (lower2T [] (eL a b) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP (Pl a b) mm s)) :=
  land_x86_proved' a b ha1 ha2 hb1 hb2 (lay := lay) (m := m) (ilen := ilen15) (base := base0) (C := Cl a b)
    (P := Pl a b) (L := layU) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by rw [bytes_l]; decide)
    (by rw [needMain_l]; decide) (fun x hx => of_decide_eq_true (List.all_eq_true.mp (needTbl_l a b) x hx)) layU_ok
    (hcanon_l a b (bytes_l a b)) retc (by rw [stubBytes_l]; decide) hD hrip hs hev

/-- **land_x86_run.** `land_x86_concrete` at the witness `cpuU`: only a's and b's int32 ranges and the source run remain. -/
theorem land_x86_run (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) {lay : Int → W} {m : WMem}
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eL a b, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ ∃ mm,
      (∃ W', S3.R3 (Cl a b) (Pl a b) layU W' (X86.runP (Pl a b) mm cpuU) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eL a b) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eL a b) []).2 j (.run (lower2T [] (eL a b) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP (Pl a b) mm cpuU)) :=
  land_x86_concrete a b ha1 ha2 hb1 hb2 (lay := lay) (driverCall_u m) rip_u hs hev

end Brownfield

#check @Brownfield.land_x86_concrete
#check @Brownfield.land_x86_run
#print axioms Brownfield.sizes_l
#print axioms Brownfield.bytes_l
#print axioms Brownfield.land_x86_concrete
#print axioms Brownfield.land_x86_run
