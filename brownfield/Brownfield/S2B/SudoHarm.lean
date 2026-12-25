/-
  row 1106 (PREDICTIONS-SUDO-HARM): THE OVERFLOW OF CVE-2021-3156 AT THE MACHINE, AND THE SAME CALL WITH BOUNDS CHECKS. The unescape loop of sudo 1.9.5p1 is called on the arguments `\` and `a`, packed in four cells; the string `bc` stands right behind them, as the environment stands behind the arguments;
  `user_args` has the four cells that sudo's caller computes. The backslash hides the NUL behind it, so the loop reads one argument too far, and the last bytes that it writes stand behind `user_args`.
  - Part 1: the machine `cpuS` and its cells: `from`'s four and the three behind them, `user_args`' four and the two behind them. Part 2: the call and what the layout calls live.
  - Part 3: the run, by the kernel on the word machine (UncheckedRun.lean). Part 4: `p1_closed_behind` and the pair.
  What it does NOT say: anything of other arguments or another place (one closed call). This layer's loop walks its strings packed in ONE buffer; sudo's own starts each argument at its own pointer.
-/
import Brownfield.S2B.RanUcFull
import Brownfield.UncheckedRun

namespace Brownfield.S2BSudoH
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua regF regF_at layFr layUa Called callR wfR plR clR lookFr lookUa CR PR stubR hcanonR bytesR_le)
open Brownfield.S2BRanC (mc mc_inR aroundS wfA plA clA apA apB call_live p1c_ran_full)
open Brownfield.SP1 (p1Out)
open Brownfield.UPB (p1Pre)
open Brownfield.UR
open Brownfield

/-! ## 1. The machine -/

/-- `cpu0` of RanUp.lean with three more cells behind `from`, 98, 99 and 0, and one more behind `user_args`. -/
def cpuS : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200200001000 8 |>.writeN 0x2001000FFFE8 4 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 4 8
      |>.writeN 0x200200001000 92 8 |>.writeN 0x200200001008 0 8 |>.writeN 0x200200001010 97 8 |>.writeN 0x200200001018 0 8
      |>.writeN 0x200200001020 98 8 |>.writeN 0x200200001028 99 8 |>.writeN 0x200200001030 0 8
      |>.writeN 0x200300001000 0x77 8 |>.writeN 0x200300001008 0x77 8 |>.writeN 0x200300001010 0x77 8 |>.writeN 0x200300001018 0x77 8
      |>.writeN 0x200300001020 0x77 8 |>.writeN 0x200300001028 0x77 8 }

theorem calledS : Called [92, 0, 97, 0] 4 0x500000 cpuS where
  stopped := by decide
  rip := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide +kernel
  envLow := by decide +kernel
  stkLow := by decide +kernel
  arg0 := by decide +kernel
  arg1 := by decide +kernel
  arg2 := by decide +kernel
  arg3 := by decide +kernel
  cells := by decide +kernel

/-- The cells of the call: `from` and `user_args`, 512 in front of `user_args` and two behind it, and the three behind `from`. -/
def tail3 : Store := regF (fr + ((4 : Nat) : Int)) 3 (mc cpuS (fr + ((4 : Nat) : Int)))
def σ12 : Store := S2BRan.stR [92, 0, 97, 0] 4 cpuS ⊎ aroundS 4 2 cpuS
def σS : Store := σ12 ⊎ tail3

theorem wf1 : (S2BRan.stR [92, 0, 97, 0] 4 cpuS).WF := wfR (by decide) (by decide) (by decide) (by decide)
theorem wf2 : (aroundS 4 2 cpuS).WF := wfA (by decide)
theorem ap12 : Apart (S2BRan.stR [92, 0, 97, 0] 4 cpuS) (aroundS 4 2 cpuS) := apB (l := [92, 0, 97, 0]) (by decide)
theorem wf12 : σ12.WF := wf_union wf1 wf2 ap12
theorem wf3 : tail3.WF := wf_region (by decide) (regF_at _ _ _)
theorem ap3 : Apart σ12 tail3 :=
  apart_union_left
    (apart_union_left (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by show fr + ((4 : Nat) : Int) ≤ _; omega))) (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inr (by unfold fr ua; omega))))
    (apart_union_left (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inr (by unfold fr ua; omega))) (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inr (by unfold fr ua; omega))))
theorem wfS : σS.WF := wf_union wf12 wf3 ap3
theorem plS : Placed σS :=
  placed_union (placed_union (plR (by decide) (by decide) (by decide) (by decide)) (plA (by decide) (by decide))) (placed_region (regF_at _ _ _) (by unfold fr; omega) (by unfold fr; omega))
theorem clS : CellsInR σS := cells_union (cells_union (clR (by decide) (by decide) (by decide) (by decide) (by decide)) clA) (cells_region (regF_at _ _ _) fun a _ => mc_inR cpuS _ a)

/-! ## 2. The call, and its live cells -/

theorem look1 : σS.R.lookup fr = some 4 := lookupR_left (lookupR_left (lookFr (l := [92, 0, 97, 0]) (by decide) (by decide) (by decide) (by decide)))
theorem look2 : σS.R.lookup ua = some 4 := lookupR_left (lookupR_left (lookUa (l := [92, 0, 97, 0]) (by decide) (by decide) (by decide) (by decide)))
theorem look3 : σS.R.lookup (fr + ((4 : Nat) : Int)) = some 3 := lookupR_right wf12 wf3 ap3 (region_lookup (regF_at _ _ _))
theorem look4 : σS.R.lookup (ua + ((4 : Nat) : Int)) = some 2 :=
  lookupR_left (lookupR_right wf1 wf2 ap12 (lookupR_right (wf_region (by decide) (regF_at _ _ _)) (wf_region (by decide) (regF_at _ _ _)) apA (region_lookup (regF_at _ _ _))))

def LS (ilen : X86.Op → Nat) : S3.Lay3 := S2BRan.layU (stubR ilen 4 2) 0x500000 (VIRBridge.Live σS scaleLay)

theorem okS (ilen : X86.Op → Nat) : (LS ilen).Ok := S2BRan.layU_ok wfS plS clS fun p n hp => by
  rcases lookupU hp with hp | hp
  · rcases lookupU hp with hp | hp
    · rcases S2BRan.inv (by decide) (by decide) (by decide) (by decide) hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Int.le_refl _
      · decide
    · rcases lookupU hp with hp | hp <;> obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp <;> unfold fr ua <;> omega
  · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
    omega

/-- The machine's own words. -/
def wS : WMem := fun a => cpuS.mem.readN a 8

/-- `from` and its length, `user_args` and its length. -/
def ρS : List W := [0x200200001000, 4, 0x200300001000, 4]

theorem callS (ilen : X86.Op → Nat) : S3.DriverCall (LS ilen) ρS wS cpuS := by
  have d := call_live (callR (l := [92, 0, 97, 0]) (Lu := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (stubR ilen 4 2) calledS) (L₂ := VIRBridge.Live σS scaleLay) (w₂ := wS) (fun _ _ => rfl)
  have e : [scaleLay fr, BitVec.ofNat 64 [92, 0, 97, 0].length, scaleLay ua, BitVec.ofNat 64 4] = ρS := by decide
  rw [e] at d
  exact d

/-- The live cells that the run may load from and store to: `from`'s four and the three behind them, `user_args`' four and the two behind them. -/
def roomS : Room where
  env := 1048544
  stk := 1048576
  buf := 2048
  live a := a == 0x200200001000 || a == 0x200200001008 || a == 0x200200001010 || a == 0x200200001018 || a == 0x200200001020 || a == 0x200200001028 || a == 0x200200001030 ||
    a == 0x200300001000 || a == 0x200300001008 || a == 0x200300001010 || a == 0x200300001018 || a == 0x200300001020 || a == 0x200300001028

theorem live1 {i : Nat} (hi : i < 4) : VIRBridge.Live σS scaleLay (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) := ⟨fr, 4, i, look1, hi, by rw [layFr]⟩
theorem live2 {i : Nat} (hi : i < 4) : VIRBridge.Live σS scaleLay (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) := ⟨ua, 4, i, look2, hi, by rw [layUa]⟩
theorem live3 {i : Nat} (hi : i < 3) : VIRBridge.Live σS scaleLay (cellAddr 0x200200001020 (BitVec.ofNat 64 i)) :=
  ⟨fr + ((4 : Nat) : Int), 3, i, look3, hi, by rw [show scaleLay (fr + ((4 : Nat) : Int)) = 0x200200001020 by decide]⟩
theorem live4 {i : Nat} (hi : i < 2) : VIRBridge.Live σS scaleLay (cellAddr 0x200300001020 (BitVec.ofNat 64 i)) :=
  ⟨ua + ((4 : Nat) : Int), 2, i, look4, hi, by rw [show scaleLay (ua + ((4 : Nat) : Int)) = 0x200300001020 by decide]⟩

/-- The test's numbers are the layout's, and what it calls live is live. -/
theorem roomS_ok (ilen : X86.Op → Nat) : RoomOk roomS (LS ilen) where
  env := by show 1048544 ≤ env0.toNat - envLo.toNat; decide
  stk := by show 1048576 ≤ rsp0.toNat + 8 - stkLo.toNat; decide
  buf := Nat.le_refl _
  live a h := by
    simp only [roomS, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact live1 (i := 0) (by decide)
    · exact live1 (i := 1) (by decide)
    · exact live1 (i := 2) (by decide)
    · exact live1 (i := 3) (by decide)
    · exact live3 (i := 0) (by decide)
    · exact live3 (i := 1) (by decide)
    · exact live3 (i := 2) (by decide)
    · exact live2 (i := 0) (by decide)
    · exact live2 (i := 1) (by decide)
    · exact live2 (i := 2) (by decide)
    · exact live2 (i := 3) (by decide)
    · exact live4 (i := 0) (by decide)
    · exact live4 (i := 1) (by decide)

/-! ## 3. The run -/

/-- What the end of the word machine's run is asked: the answer (`user_args`, as a flag 1 and an offset 0), 0, 97, 32, 98 in `user_args`, and 99 and 0 in the two cells behind it. -/
def endS : Option (List W × WMem) → Bool
  | some (ws, m) => ws == [1, 0] && m 0x200300001000 == 0 && m 0x200300001008 == 97 && m 0x200300001010 == 32 && m 0x200300001018 == 98 && m 0x200300001020 == 99 && m 0x200300001028 == 0
  | none => false

set_option maxRecDepth 200000 in
/-- **The word machine's run, by the kernel.** -/
theorem run_end : endS (runU (lower2T Γp (eTyUp 4 2) []).2 roomS 20000 (.run (lower2T Γp (eTyUp 4 2) []).1 ρS [], wS)) = true := by
  by_kernel

set_option maxRecDepth 200000 in
theorem tbl_len : Nat.ble ((lower2T Γp (eTyUp 4 2) []).2.length + 1) (2 ^ 64) = true := by by_kernel

set_option maxRecDepth 200000 in
theorem tbl_lt : (lower2T Γp (eTyUp 4 2) []).2.length < 2 ^ 64 := Nat.le_of_ble_eq_true tbl_len

/-! ## 4. The machine -/

/-- **`p1_closed_behind`: WITHOUT BOUNDS CHECKS.** The arguments `\` and `a`, packed, `bc` right behind them, `user_args` of the four cells that sudo's caller computes. The program comes back to its caller with the status of a normal return; `user_args` holds 0, 97, 32, 98,
and the two cells behind it, which held 0x77, hold 99 and 0: the end of the string that stands behind the arguments. -/
theorem p1_closed_behind : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200120000008 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001008 8 = 97 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001010 8 = 32 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001018 8 = 98 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001020 8 = 99 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001028 8 = 0 := by
  have hr := run_end
  cases h : runU (lower2T Γp (eTyUp 4 2) []).2 roomS 20000 (.run (lower2T Γp (eTyUp 4 2) []).1 ρS [], wS) with
  | none => rw [h] at hr; cases hr
  | some r =>
    obtain ⟨ws, m'⟩ := r
    rw [h] at hr
    simp only [endS, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨rfl, c0⟩, c1⟩, c2⟩, c3⟩, b0⟩, b1⟩ := hr
    have hlen := S2BRan.S4.ilen_ok
    obtain ⟨n, hR⟩ := lower3u_runs (C := CR S2BRan.S4.ilen 4 2) (p := PR S2BRan.S4.ilen 4 2) (L := LS S2BRan.S4.ilen) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt (bytesR_le _ 4 2 fun o => (hlen o).2) (by decide)) tbl_lt (okS _) (hcanonR _ 4 2 fun o => (hlen o).2) (by decide) rfl (callS _) rfl (roomS_ok _) h
    simp only [S3.R3] at hR
    obtain ⟨⟨-, r2, -, r4⟩, ⟨-, -, -, hrep⟩, -, hW⟩ := hR
    exact ⟨n, r2, r4, hW 0 (show 0 < 2 by decide), hW 1 (show 1 < 2 by decide),
      (hrep _ (live2 (i := 0) (by decide))).trans c0, (hrep _ (live2 (i := 1) (by decide))).trans c1, (hrep _ (live2 (i := 2) (by decide))).trans c2, (hrep _ (live2 (i := 3) (by decide))).trans c3,
      (hrep _ (live4 (i := 0) (by decide))).trans b0, (hrep _ (live4 (i := 1) (by decide))).trans b1⟩

/-- **WITH BOUNDS CHECKS,** on the same machine: the status is FAULT, and the two cells behind `user_args` hold the 0x77 that they held. -/
theorem p1c_closed_behind : ∃ n, (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).rip = 0x500000 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200130000000 8 = 1 ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001020 8 = 0x77 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001028 8 = 0x77 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, hB⟩ := p1c_ran_full S2BRan.S4.ilen_ok 4 2 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) (by decide) 4 (by decide) (by decide) 2 (by decide) (by decide) (by decide) calledS
  rcases hor with ⟨S, hS, -⟩ | ⟨-, h4, -⟩
  · exact absurd (hS.symm.trans (show p1Out [92, 0, 97, 0] (BitVec.ofInt 64 2).toNat = none by decide)) (by simp)
  · exact ⟨n, h2, h4, (hB 0 (by decide)).trans (by decide +kernel), (hB 1 (by decide)).trans (by decide +kernel)⟩

/-- **The CVE and its containment by checks, on one machine.** Before the call the two cells behind `user_args` hold 0x77. The program without checks comes back as if all were well (status 0), and they hold 99 and 0. The program with checks comes back with the status FAULT (1), and they hold 0x77. -/
theorem cve_2021_3156_pair : (cpuS.mem.readN 0x200300001020 8 = 0x77 ∧ cpuS.mem.readN 0x200300001028 8 = 0x77) ∧
    (∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001020 8 = 99 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001028 8 = 0) ∧
    ∃ n, (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).rip = 0x500000 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200130000000 8 = 1 ∧
      (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001020 8 = 0x77 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 4 2) n cpuS).mem.readN 0x200300001028 8 = 0x77 := by
  obtain ⟨n, a1, a2, -, -, -, -, -, -, a3, a4⟩ := p1_closed_behind
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨n, a1, a2, a3, a4⟩, p1c_closed_behind⟩

end Brownfield.S2BSudoH

#print axioms Brownfield.S2BSudoH.run_end
#print axioms Brownfield.S2BSudoH.p1_closed_behind
#print axioms Brownfield.S2BSudoH.p1c_closed_behind
#print axioms Brownfield.S2BSudoH.cve_2021_3156_pair
