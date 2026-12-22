/-
  row 1104 (PREDICTIONS-CARES-HARM, CH3 and CH4): THE HARM OF CVE-2016-5180 AT THE MACHINE, AND THE SAME CALL WITH BOUNDS CHECKS. The name writer of c-ares 1.11.0 is called on `\.` that lies right behind the two cells which 1.11.0 allots for it; the bytes of the answer are three.
  - Part 1: the program without checks at the addresses of s4/, RanEvc.lean's text over `lower3u`. Part 2: the machine `cpuB` (RanBehind.lean) as a call of it, and its live cells: the two of the buffer, the three of the name.
  - Part 3: the run, by the kernel on the word machine (UncheckedRun.lean). Part 4: `wvu_closed_behind` and the pair.
  What it does NOT say: anything of another name or another place (one closed call), or of what the caller does with the name afterwards.
-/
import Brownfield.S2B.RanBehind
import Brownfield.UncheckedRun

namespace Brownfield.S2BRanH
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua regF regF_at layUa)
open Brownfield.S2BRanC (held_union mc call_live)
open Brownfield.S2BRanB
open Brownfield.UR
open Brownfield

/-! ## 1. The code -/

section
variable (ilen : X86.Op → Nat)

def CRu : S3.Ctx3 := S3.ctxOfU ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base
def PRu : X86.Program := S3.lower3u ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base

set_option maxRecDepth 200000 in
theorem size_boundU : Nat.ble (15 * (S3.entryStub (S3.mainAddr (CRu ilen)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes).length
      + gszB (CRu ilen) (lower2T Γw eTyW []).1
      + ((lower2T Γw eTyW []).2.zipIdx.map fun p => gszB (CRu ilen) p.1.2).sum) (2 ^ 40) = true := by
  by_kernel

theorem bytesU_le (h : ∀ o, ilen o ≤ 15) : S3.bytes (CRu ilen) (S3.allCode (CRu ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) ≤ 2 ^ 40 := by
  have hC : ∀ o, (CRu ilen).ilen o ≤ 15 := h
  refine Nat.le_trans (bytes_allCode_le hC _ _) (Nat.le_trans ?_ (Nat.le_of_ble_eq_true (size_boundU ilen)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (bytes_le_len hC _) _) _

theorem hcanonU (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PRu ilen).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (CRu ilen) base (S3.allCode (CRu ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) := X86.at?_mem_at hi
  have hb0 : base.toNat = 0x200000000000 := by decide
  have hb := bytesU_le ilen h
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- The entry stub's return point. -/
def stubU : W := base + BitVec.ofNat 64 (S3.bytes (CRu ilen) (S3.stubHead (CRu ilen)))

end

/-! ## 2. The call -/

/-- The cells of `cpuB` around the call: the buffer's two, the name's three, 512 in front and one behind. -/
def σB : Store := stB [92, 46, 0] 2 cpuB ⊎ aroundB 3 2 1 cpuB

theorem wf1 : (stB [92, 46, 0] 2 cpuB).WF := wfN (by decide) (by decide)
theorem wf2 : (aroundB 3 2 1 cpuB).WF := wfA (by decide)
theorem ap12 : Apart (stB [92, 46, 0] 2 cpuB) (aroundB 3 2 1 cpuB) := apB (l := [92, 46, 0])
theorem wfB : σB.WF := wf_union wf1 wf2 ap12
theorem plB : Placed σB := placed_union (plN (by decide) (by decide)) (plA (by decide) (by decide) (by decide))
theorem clB : CellsInR σB := cells_union (clN (by decide)) clA
theorem heldB : S2BXC.Held σB cpuB.mem := held_union wf1 (disj_of_apart wf1 wf2 ap12) wf2 (heldN (by decide) (by decide) (by decide) (by decide) calledB2) (heldA (by decide))

theorem lookName : σB.R.lookup (ua + ((2 : Nat) : Int)) = some 3 := lookupR_left (lookupR_left (region_lookup (regF_at _ _ _)))
theorem lookBuf : σB.R.lookup ua = some 2 :=
  lookupR_left (lookupR_right (wf_region (by decide) (regF_at _ _ _)) (wf_region (by decide) (regF_at _ _ _)) apN (region_lookup (regF_at _ _ _)))

def LB (ilen : X86.Op → Nat) : S3.Lay3 := S2BRan.layU (stubU ilen) 0x500000 (VIRBridge.Live σB scaleLay)

theorem okL (ilen : X86.Op → Nat) : (LB ilen).Ok := S2BRan.layU_ok wfB plB clB fun p n hp => by
  rcases lookupU hp with hp | hp <;> rcases lookupU hp with hp | hp <;> obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp <;> unfold fr ua <;> omega

/-- The machine's own words. -/
def wB : WMem := fun a => cpuB.mem.readN a 8

/-- The name's address and its length, the buffer's address and its length. -/
def ρB : List W := [0x200300001010, 3, 0x200300001000, 2]

theorem callU (ilen : X86.Op → Nat) : S3.DriverCall (LB ilen) ρB wB cpuB := by
  have d := call_live (callB (l := [92, 46, 0]) (Lu := 2) (by decide) wfB plB clB heldB (stubU ilen) calledB2) (L₂ := VIRBridge.Live σB scaleLay) (w₂ := wB) (fun _ _ => rfl)
  have e : [scaleLay (ua + ((2 : Nat) : Int)), BitVec.ofNat 64 [92, 46, 0].length, scaleLay ua, BitVec.ofNat 64 2] = ρB := by decide
  rw [e] at d
  exact d

/-- The live cells that the run may store to, the buffer's two and the name's three, and the two capabilities that it may load through, the name's and the buffer's. (The writer reads its buffer once in this run, at its first cell: bf-1490, a trace.) -/
def roomH : Room where
  env := 1048544
  stk := 1048576
  buf := 2048
  live a := a == 0x200300001000 || a == 0x200300001008 || a == 0x200300001010 || a == 0x200300001018 || a == 0x200300001020
  cap b l := b == 0x200300001010 && l == 3 || b == 0x200300001000 && l == 2

theorem live_name {i : Nat} (hi : i < 3) : VIRBridge.Live σB scaleLay (cellAddr 0x200300001010 (BitVec.ofNat 64 i)) :=
  ⟨ua + ((2 : Nat) : Int), 3, i, lookName, hi, by rw [show scaleLay (ua + ((2 : Nat) : Int)) = 0x200300001010 by decide]⟩

theorem live_buf {i : Nat} (hi : i < 2) : VIRBridge.Live σB scaleLay (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) :=
  ⟨ua, 2, i, lookBuf, hi, by rw [layUa]⟩

/-- The test's numbers are the layout's, and what it calls live is live. -/
theorem roomH_ok (ilen : X86.Op → Nat) : RoomOk roomH (LB ilen) where
  env := by show 1048544 ≤ env0.toNat - envLo.toNat; decide
  stk := by show 1048576 ≤ rsp0.toNat + 8 - stkLo.toNat; decide
  buf := Nat.le_refl _
  live a h := by
    simp only [roomH, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact live_buf (i := 0) (by decide)
    · exact live_buf (i := 1) (by decide)
    · exact live_name (i := 0) (by decide)
    · exact live_name (i := 1) (by decide)
    · exact live_name (i := 2) (by decide)
  cap b l h i h1 h2 := by
    simp only [roomH, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have hi := BitVec.toInt_eq_toNat_cond i
    have hi' := i.isLt
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h3 : (3 : W).toInt = 3 := by decide
      have e := live_name (i := i.toNat) (by split at hi <;> omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
      exact e
    · have h3 : (2 : W).toInt = 2 := by decide
      have e := live_buf (i := i.toNat) (by split at hi <;> omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
      exact e

/-! ## 3. The run -/

/-- What the end of the word machine's run is asked: the answer 3, the buffer 1 and 46, the name 0, 46, 0. -/
def endB : Option (List W × WMem) → Bool
  | some (ws, m) => ws == [3] && m 0x200300001000 == 1 && m 0x200300001008 == 46 && m 0x200300001010 == 0 && m 0x200300001018 == 46 && m 0x200300001020 == 0
  | none => false

set_option maxRecDepth 200000 in
/-- **The word machine's run, by the kernel.** -/
theorem run_end : endB (runU (lower2T Γw eTyW []).2 roomH 4000 (.run (lower2T Γw eTyW []).1 ρB [], wB)) = true := by
  by_kernel

set_option maxRecDepth 200000 in
theorem tbl_len : Nat.ble ((lower2T Γw eTyW []).2.length + 1) (2 ^ 64) = true := by by_kernel

set_option maxRecDepth 200000 in
theorem tbl_lt : (lower2T Γw eTyW []).2.length < 2 ^ 64 := Nat.le_of_ble_eq_true tbl_len

/-! ## 4. The machine -/

/-- **`wvu_closed_behind`: WITHOUT BOUNDS CHECKS.** The machine of `wvc_closed_behind`, `\.` right behind the two cells that 1.11.0 allots, and the program that the compiler makes of the same term without checks. It comes back to its caller with the status of a normal return and the answer 3; the two cells hold 1 and 46, and the third byte of the answer, a 0, stands on the name's first byte: where 92, 46, 0 was, 0, 46, 0 is. -/
theorem wvu_closed_behind : ∃ n, (X86.runP (PRu S2BRan.S4.ilen) n cpuB).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200120000000 8 = 3 ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001008 8 = 46 ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001010 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001018 8 = 46 ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001020 8 = 0 := by
  have hr := run_end
  cases h : runU (lower2T Γw eTyW []).2 roomH 4000 (.run (lower2T Γw eTyW []).1 ρB [], wB) with
  | none => rw [h] at hr; cases hr
  | some r =>
    obtain ⟨ws, m'⟩ := r
    rw [h] at hr
    simp only [endB, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨rfl, c0⟩, c1⟩, n0⟩, n1⟩, n2⟩ := hr
    have hlen := S2BRan.S4.ilen_ok
    obtain ⟨n, hR⟩ := lower3u_runs (C := CRu S2BRan.S4.ilen) (p := PRu S2BRan.S4.ilen) (L := LB S2BRan.S4.ilen) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt (bytesU_le _ fun o => (hlen o).2) (by decide)) tbl_lt (okL _) (hcanonU _ fun o => (hlen o).2) (by decide) rfl (callU _) rfl (roomH_ok _) h
    simp only [S3.R3] at hR
    obtain ⟨⟨-, r2, -, r4⟩, ⟨-, -, -, hrep⟩, -, hW⟩ := hR
    exact ⟨n, r2, r4, hW 0 (show 0 < 1 by decide), (hrep _ (live_buf (i := 0) (by decide))).trans c0, (hrep _ (live_buf (i := 1) (by decide))).trans c1,
      (hrep _ (live_name (i := 0) (by decide))).trans n0, (hrep _ (live_name (i := 1) (by decide))).trans n1, (hrep _ (live_name (i := 2) (by decide))).trans n2⟩

/-- **The CVE and its repair by checks, on one machine.** `\.` in the three cells from 0x200300001010, right behind a buffer of two. The program without checks comes back as if all were well (status 0), and the name's first byte, 92, is a 0. The program with checks comes back with the status FAULT (1), and it is 92. -/
theorem cve_2016_5180_pair : cpuB.mem.readN 0x200300001010 8 = 92 ∧
    (∃ n, (X86.runP (PRu S2BRan.S4.ilen) n cpuB).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001010 8 = 0) ∧
    ∃ n, (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuB).rip = 0x500000 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200130000000 8 = 1 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001010 8 = 92 := by
  obtain ⟨n, a1, a2, -, -, -, a3, -⟩ := wvu_closed_behind
  obtain ⟨m, b1, b2, -, -, b3, -⟩ := wvc_closed_behind
  exact ⟨by decide +kernel, ⟨n, a1, a2, a3⟩, m, b1, b2, b3⟩

/-- **What s4/EmitCares.lean prints as `plain` is this program,** with the lengths that it prints by. -/
theorem wvu_prog : S3.lower3B false S2BRan.S4.ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base = PRu S2BRan.S4.ilen := rfl

end Brownfield.S2BRanH

#print axioms Brownfield.S2BRanH.run_end
#print axioms Brownfield.S2BRanH.wvu_closed_behind
#print axioms Brownfield.S2BRanH.cve_2016_5180_pair
#print axioms Brownfield.S2BRanH.wvu_prog
