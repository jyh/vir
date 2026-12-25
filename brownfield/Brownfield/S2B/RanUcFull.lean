/-
  row 1098, step 2 (PREDICTIONS-SUDO-BUFFER): WHAT `user_args` HOLDS WHEN THE CHECKED LOOP OF CVE-2021-3156 ENDS IN FAULT: in cell i the i-th byte that the loop writes (`p1Pre`, SudoP1Pre.lean), if it comes to one, and otherwise what the cell held.
  - Part 1: `p1c_fault_full`: `p1c_fault` with it, at the machine. Part 2: `p1c_ran_full`: `p1c_ran` with it, in raw cells. Part 3: a closed call that is refused at a read behind `from`.
  `p1c_fault_full` and `p1c_ran_full` are the texts of the two older theorems, put in by a script; only what speaks of `user_args` at a FAULT is new.
  What it does NOT say: that these bytes are a part of the right text (from the first hit of the bug on they are not), and which access was refused.
-/
import Brownfield.SudoP1Pre
import Brownfield.S2B.RanUc

namespace Brownfield.S2BXCF
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SU (put vT bsR)
open Brownfield.SP1 (p1Out)
open Brownfield
open Brownfield.S2BXC (Held frameR frameH)
open Brownfield.UPB (p1Pre)

/-! ## 1. The machine at a FAULT -/

/-- **`p1c_fault` with the buffer:** the machine ends in FAULT, `from` and the caller's other cells are as they were, and cell i of `user_args` holds the i-th byte that the loop writes, or what it held where the loop does not come so far. -/
theorem p1c_fault_full (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int)
    (hszR : inRange size = true) (hkR : inRange k = true)
    (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (hS : ¬ ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hfR : (σ ⊎ σf).R.lookup fr = some Lf) (huR : (σ ⊎ σf).R.lookup ua = some Lu)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOf ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base)
    (hp : p = S3.lower3 ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γp (eTyUp size k) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γp (eTyUp size k) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a)
    (hEnv : 8 * 50 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :
    ∃ mm, ∃ m', S3.R3 C p Ly (.fault, m') (X86.runP p mm cpu) ∧
          (∀ i : Nat, i < Lf → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay fr) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (ff (fr + (i : Int)))) ∧
          Held σf (X86.runP p mm cpu).mem ∧
          ∀ i : Nat, i < Lu → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay ua) (BitVec.ofNat 64 i)) 8 =
            BitVec.ofInt 64 (if i < (p1Pre (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).length then (((p1Pre (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).getD i 0 : Nat) : Int) else fu (ua + (i : Int))) := by
  obtain ⟨c, hc, hLO⟩ := UPB.p1u_fault_pre (ua := ua) (size := size) (fu := fu) hk hS σ σf hP hd hw
  obtain ⟨S', hs', hf', hst⟩ := CHK.fault_transfer (up_frag_eUp' size k fr ua) (up_frag_typed size k fr ua) (up_lowerT_link size k fr ua).symm hc (TF.loadOut_faults hLO)
  have h := S3.B.G.compile_x86_checked_fault Γp [true, true] (eTyUp size k) upTr [.const (.cap fr), .const (.cap ua)] _
    (up_typedB size k) (up_wfB size k) (up_fnOk size k) (up_ok2 size k hszR hkR) (up_hlen fr ua) (up_good fr ua)
    (up_hT size k) (envRel_cap2 hfR huR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (up_srcInRange_typed size k fr ua Lf (σ ⊎ σf) hfR (by have := hpl fr Lf hfR; omega)) S' hs' hf'
  obtain ⟨mm, m', hR, -, hm', hRR⟩ := WRD.left_of_noRes h (RT.roomy_noRes (up_roomy size k) rfl hEnv hStk)
  obtain ⟨as, τ, e, q, j, σq, rfl, hdq, -, -, -, hQ⟩ := hLO
  have hσ' : S'.2 = σq ⊎ σf := hst
  refine ⟨mm, m', hR, fun i hi => ?_, fun q n hq i hi v hv' => ?_, fun i hi => ?_⟩
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) (sep_comm hQ) hi
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq
  · have hRq := frameR hdq hq
    have hHq := frameH hdq hv'
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) hQ hi
    rw [← hσ'] at hRq hHq
    exact (S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq).trans (congrArg (BitVec.ofInt 64) (UPB.put_take_at ua _ fu hi))

end Brownfield.S2BXCF

namespace Brownfield.S2BRanC
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SU (put vT)
open Brownfield.SP1 (p1Out)
open Brownfield.S2BXC (Held)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS bsR_ffL wfR plR clR sepR lookFr lookUa callR cpu0 called0)
open Brownfield
open Brownfield.UPB (p1Pre)

/-! ## 2. From raw cells to raw cells -/

/-- **`p1c_ran_full`: `p1c_ran` with `user_args` at a FAULT.** The premises are those of `p1c_ran`. The machine comes back to its caller; a text for k arguments fits `user_args` and is in it, or the status is FAULT, and cell i of `user_args` holds the i-th byte that the loop writes, if it comes so far, and otherwise what it held.
In both cases `from`, the 512 cells in front of `user_args` and the M cells behind it are as they were. So every one of these cells is known after every call. -/
theorem p1c_ran_full {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hl : 0 < l.length) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    ∃ n, ((X86.runP (PR ilen size k) n s).stopped = false ∧ (X86.runP (PR ilen size k) n s).rip = ret0 ∧ (X86.runP (PR ilen size k) n s).regs.get .rsp = 0x200110100000) ∧
      ((∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ∧
          (X86.runP (PR ilen size k) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200120000008 8 = 0 ∧
          (∀ i : Nat, i < S.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((S.dropLast ++ [0]).getD i 0)) ∧
          ∀ i : Nat, S.length ≤ i → i < Lu → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∨
        ((¬ ∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 1 ∧
          ∀ i : Nat, i < Lu → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 =
            if i < (p1Pre l (BitVec.ofInt 64 k).toNat).length then BitVec.ofNat 64 ((p1Pre l (BitVec.ofInt 64 k).toNat).getD i 0) else s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8)) ∧
      (∀ i : Nat, i < l.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) ∧
      (∀ i : Nat, i < 512 → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 := by
  have w1 := wfR (s := s) hl hl2 hu hu2
  have w2 := wfA (Lu := Lu) (s := s) hM
  have ap := apB (l := l) (Lu := Lu) (M := M) (s := s) hl2
  have dj := disj_of_apart w1 w2 ap
  have hw := wf_union w1 w2 ap
  have hpl := placed_union (plR (s := s) hl hl2 hu hu2) (plA (Lu := Lu) (M := M) (s := s) hu2 hM2)
  have hcl := cells_union (clR (s := s) hl hl2 hu hu2 hb) (clA (Lu := Lu) (M := M) (s := s))
  have hH := held_union w1 dj w2 (heldR hl hl2 hu hu2 h) (heldA (Lu := Lu) (M := M) (s := s) hM)
  have hlo : ∀ p n, (S2BRan.stR l Lu s ⊎ aroundS Lu M s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases lookupU hp with hp | hp
    · rcases S2BRan.inv hl hl2 hu hu2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Int.le_refl _
      · unfold fr ua; omega
    · rcases lookupU hp with hp | hp
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
  have hbytes := bytesR_le ilen size k fun o => (hlen o).2
  have hfR := lookupR_left (σ₂ := aroundS Lu M s) (lookFr (s := s) hl hl2 hu hu2)
  have huR := lookupR_left (σ₂ := aroundS Lu M s) (lookUa (s := s) hl hl2 hu hu2)
  -- the call, with the live cells of all four regions
  have hD : S3.DriverCall (S2BRan.layU (stubR ilen size k) ret0 (VIRBridge.Live (S2BRan.stR l Lu s ⊎ aroundS Lu M s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 l.length, scaleLay ua, BitVec.ofNat 64 Lu]
      (scaleMem (S2BRan.stR l Lu s ⊎ aroundS Lu M s)) s := by
    have d := callR hl hl2 hu hu2 hb (stubR ilen size k) h
    exact call_live d (rep_of_held hw hpl hcl hH)
  have hnm := Nat.le_of_ble_eq_true (need_main size k)
  have hnt : ∀ x ∈ (lower2T Γp (eTyUp size k) []).2, S3.needW x.2 ≤ 2048 := fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 (need_tbl size k) x hx)
  have hE : 8 * 50 ≤ env0.toNat - envLo.toNat := by decide
  have hT : 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat := by decide
  -- what the cells around say, at either end
  have around : ∀ mem : X86.Mem, Held (aroundS Lu M s) mem →
      (∀ i : Nat, i < 512 → mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 := by
    intro mem H
    have djA := disj_of_apart (wf_region (by decide) (regF_at (ua - 512) 512 (mc s (ua - 512)))) (wf_region hM (regF_at (ua + (Lu : Int)) M (mc s (ua + (Lu : Int))))) apA
    constructor
    · intro i hi
      have hin : Store.InRegion (ua - 512 + (i : Int)) (ua - 512) 512 := by unfold Store.InRegion; omega
      have hv := leftH (σq := regF (ua - 512) 512 (mc s (ua - 512))) (σf := regF (ua + (Lu : Int)) M (mc s (ua + (Lu : Int)))) (a := ua - 512 + (i : Int)) (v := mc s (ua - 512) (ua - 512 + (i : Int))) (by rw [(regF_at _ _ _).2, if_pos hin])
      have e := H (ua - 512) 512 (lookupR_left (region_lookup (regF_at _ _ _))) i hi _ hv
      rw [mc_at, front_addr] at e
      exact e
    · intro i hi
      have hin : Store.InRegion (ua + (Lu : Int) + (i : Int)) (ua + (Lu : Int)) M := by unfold Store.InRegion; omega
      have hv := S2BXC.frameH djA (a := ua + (Lu : Int) + (i : Int)) (v := mc s (ua + (Lu : Int)) (ua + (Lu : Int) + (i : Int))) (by rw [(regF_at _ _ _).2, if_pos hin])
      have e := H (ua + (Lu : Int)) M (S2BXC.frameR djA (region_lookup (regF_at _ _ _))) i hi _ hv
      rw [mc_at, behind_addr hu2 (by omega)] at e
      exact e
  by_cases hS : ∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu
  · obtain ⟨S, hS, hL⟩ := hS
    have hSp : 0 < S.length := by have := Brownfield.SP1.p1Out_count _ _ _ hS; omega
    obtain ⟨n, σ', ws, m', hR, hv, hua, hfr, hA⟩ := S2BXC.p1c_done ua fr size k Lu l.length (fuS s) (ffL l) S hszR hkR hk (by rw [bsR_ffL l hb]; exact hS) hL
      (S2BRan.stR l Lu s) (aroundS Lu M s) (sepR hl hl2 hu hu2) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen size k) (p := PR ilen size k) (Ly := S2BRan.layU (stubR ilen size k) ret0 (VIRBridge.Live (S2BRan.stR l Lu s ⊎ aroundS Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen size k fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
    have hv' : VIRC.B.VRel (lower2T Γp (eTyUp size k) []).2 scaleLay σ' (Ty.prod (Ty.base BTy.bool) (Ty.base BTy.int)) (Val.pair (Val.const (.bool true)) (Val.const (.int 0))) ws := hv
    have hws : ws = [1, 0] := by
      cases hv' with
      | pair h1 h2 => cases h1; cases h2; rfl
    subst hws
    rw [layUa] at hua
    rw [layFr] at hfr
    have hd : (S.dropLast ++ [0]).length = S.length := by rw [List.length_append, List.length_dropLast, List.length_singleton]; omega
    refine ⟨n, ⟨r1, r2, r3⟩, .inl ⟨S, hS, hL, r4, ?_, ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩, fun i hi => ?_, (around _ hA).1, (around _ hA).2⟩
    · exact hW 0 (show 0 < 2 by decide)
    · exact hW 1 (show 1 < 2 by decide)
    · rw [hua i (by omega)]
      show BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((S.dropLast ++ [0]).length : Int) then (((S.dropLast ++ [0]).getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int) else _) = _
      rw [if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
    · rw [hua i h2]
      show BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((S.dropLast ++ [0]).length : Int) then _ else (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) = _
      rw [if_neg (by omega), show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
    · rw [hfr i hi]
      show BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int)) = _
      rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]
  · obtain ⟨n, m', hR, hfr, hA, hua⟩ := S2BXCF.p1c_fault_full ua fr size k Lu l.length (fuS s) (ffL l) hszR hkR hk (by rw [bsR_ffL l hb]; exact hS)
      (S2BRan.stR l Lu s) (aroundS Lu M s) (sepR hl hl2 hu hu2) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen size k) (p := PR ilen size k) (Ly := S2BRan.layU (stubR ilen size k) ret0 (VIRBridge.Live (S2BRan.stR l Lu s ⊎ aroundS Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen size k fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -⟩ := hR
    rw [layFr] at hfr
    rw [layUa, bsR_ffL l hb] at hua
    refine ⟨n, ⟨r1, r2, r3⟩, .inr ⟨hS, r4, fun i hi => ?_⟩, fun i hi => ?_, (around _ hA).1, (around _ hA).2⟩
    · rw [hua i hi]
      by_cases h' : i < (p1Pre l (BitVec.ofInt 64 k).toNat).length
      · rw [if_pos h', if_pos h', BitVec.ofInt_natCast]
      · rw [if_neg h', if_neg h']
        show BitVec.ofInt 64 ((s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) = _
        rw [show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
    · rw [hfr i hi]
      show BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int)) = _
      rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]

/-! ## 3. A closed call -/

/-- **`\` NUL `a` NUL, k = 2, four cells that hold 0x77:** the backslash hides the first NUL, the loop runs out of `from`, and the status is FAULT. It has written NUL, `a` and a space; the fourth cell holds the 0x77 that it held. -/
theorem p1c_closed_full : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200130000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001008 8 = 97 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001010 8 = 32 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001018 8 = 0x77 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, -⟩ := p1c_ran_full S2BRan.S4.ilen_ok 4 2 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) (by decide) called0
  have e : p1Pre [92, 0, 97, 0] (BitVec.ofInt 64 2).toNat = [0, 97, 32] := by decide
  rw [e] at hor
  rcases hor with ⟨S, hS, -⟩ | ⟨-, h4, hu⟩
  · exact absurd (hS.symm.trans (show p1Out [92, 0, 97, 0] (BitVec.ofInt 64 2).toNat = none by decide)) (by simp)
  · exact ⟨n, h2, h4, (hu 0 (by decide)).trans (if_pos (by decide)), (hu 1 (by decide)).trans (if_pos (by decide)), (hu 2 (by decide)).trans (if_pos (by decide)),
      (hu 3 (by decide)).trans ((if_neg (by decide)).trans (by decide +kernel))⟩

end Brownfield.S2BRanC

#print axioms Brownfield.S2BXCF.p1c_fault_full
#print axioms Brownfield.S2BRanC.p1c_ran_full
#print axioms Brownfield.S2BRanC.p1c_closed_full
