/-
  row 1077, object 2 (PREDICTIONS-SUDO-P1-CHECKED): THE LOOP OF CVE-2021-3156, COMPILED WITH BOUNDS CHECKS (`lower3`), ON EVERY INPUT. For any `from`, any `size` and any k that is not 0 as a word, in any store around the two buffers:
  - `p1c_done`: where `p1Out` has a text S that fits `user_args`, the machine returns `user_args` with S in it, its last byte made a NUL (the right text or not, as without checks);
  - `p1c_fault`: where it has none or it does not fit, the machine comes back with the status FAULT;
  - and at both ends `from` and every cell of the store around (`Held`) are as they were. What is in `user_args` at a FAULT is not said.
  The premises on the store, the code, the layout and the call are cut from `p1_x86_any_out_reaches` by a script; there is none on what the arguments say.
-/
import Brownfield.S2B.CheckedEnd
import Brownfield.S2B.X86UpAny

namespace Brownfield.S2BXC
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SU (put vT bsR)
open Brownfield.SP1 (p1Out)
open Brownfield

/-- The machine holds the cells of σ, each at its address. -/
def Held (σ : Store) (mem : X86.Mem) : Prop :=
  ∀ q n, σ.R.lookup q = some n → ∀ i : Nat, i < n → ∀ v, σ.H.lookup (q + (i : Int)) = some v → mem.readN (cellAddr (scaleLay q) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 v

theorem frameR {σq σf : Store} (hd : Store.Disj σq σf) {q : Int} {n : Nat} (h : σf.R.lookup q = some n) : (σq ⊎ σf).R.lookup q = some n := by
  show (σq.R ∪ σf.R).lookup q = _
  rw [Finmap.lookup_union_right (fun hm => hd.2 q hm (Finmap.mem_iff.2 ⟨n, h⟩))]
  exact h

theorem frameH {σq σf : Store} (hd : Store.Disj σq σf) {a v : Int} (h : σf.H.lookup a = some v) : (σq ⊎ σf).H.lookup a = some v := by
  show (σq.H ∪ σf.H).lookup a = _
  rw [Finmap.lookup_union_right (fun hm => hd.1 a hm (Finmap.mem_iff.2 ⟨v, h⟩))]
  exact h

/-- **THE FIRST END.** -/
theorem p1c_done (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (S : List Nat)
    (hszR : inRange size = true) (hkR : inRange k = true)
    (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (hS : p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S) (hL : S.length ≤ Lu)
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
    ∃ mm, ∃ σ' ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γp (eTyUp size k) []).2 scaleLay σ' upTr (valOf vT) ws ∧
          (∀ i : Nat, i < Lu → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay ua) (BitVec.ofNat 64 i)) 8 =
            BitVec.ofInt 64 ((put ua (S.dropLast ++ [0]) fu) (ua + (i : Int)))) ∧
          (∀ i : Nat, i < Lf → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay fr) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (ff (fr + (i : Int)))) ∧
          Held σf (X86.runP p mm cpu).mem := by
  obtain ⟨a, w, σ', hs, hwv⟩ := S2BXU.p1_halts_any ua fr size k Lu Lf fu ff S hk hS hL σ σf hP hd hw
  have h := S3.B.G.compile_x86_checked_mem Γp [true, true] (eTyUp size k) upTr [.const (.cap fr), .const (.cap ua)] _
    (up_typedB size k) (up_wfB size k) (up_fnOk size k) (up_ok2 size k hszR hkR) (up_hlen fr ua) (up_good fr ua)
    (up_hT size k) (envRel_cap2 hfR huR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (up_srcInRange_typed size k fr ua Lf (σ ⊎ σf) hfR (by have := hpl fr Lf hfR; omega)) a σ' w hs hwv
  obtain ⟨mm, ws, m', hR, hv, -, hm', hRR⟩ := WRD.left_of_noRes h (RT.roomy_noRes (up_roomy size k) rfl hEnv hStk)
  obtain ⟨hval, σq, hdq, hσ', hQ⟩ := S2BXU.p1_typed_any ua fr size k Lu Lf fu ff S hk hS hL σ σf hP hd hw a w σ' hs hwv
  rw [hval] at hv
  refine ⟨mm, σ', ws, m', hR, hv, fun i hi => ?_, fun i hi => ?_, fun q n hq i hi v hv' => ?_⟩
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) hQ hi
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) (sep_comm hQ) hi
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq
  · have hRq := frameR hdq hq
    have hHq := frameH hdq hv'
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq

/-- **THE SECOND END.** The bug's overflow, and every other way out of the two buffers, stops here. -/
theorem p1c_fault (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int)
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
          Held σf (X86.runP p mm cpu).mem := by
  obtain ⟨c, hc, hLO⟩ := UPX.p1u_fault (ua := ua) (size := size) (fu := fu) hk hS σ σf hP hd hw
  obtain ⟨S', hs', hf', hst⟩ := CHK.fault_transfer (up_frag_eUp' size k fr ua) (up_frag_typed size k fr ua) (up_lowerT_link size k fr ua).symm hc (TF.loadOut_faults hLO)
  have h := S3.B.G.compile_x86_checked_fault Γp [true, true] (eTyUp size k) upTr [.const (.cap fr), .const (.cap ua)] _
    (up_typedB size k) (up_wfB size k) (up_fnOk size k) (up_ok2 size k hszR hkR) (up_hlen fr ua) (up_good fr ua)
    (up_hT size k) (envRel_cap2 hfR huR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (up_srcInRange_typed size k fr ua Lf (σ ⊎ σf) hfR (by have := hpl fr Lf hfR; omega)) S' hs' hf'
  obtain ⟨mm, m', hR, -, hm', hRR⟩ := WRD.left_of_noRes h (RT.roomy_noRes (up_roomy size k) rfl hEnv hStk)
  obtain ⟨as, τ, e, q, j, σq, rfl, hdq, -, -, -, g, hQ⟩ := hLO
  have hσ' : S'.2 = σq ⊎ σf := hst
  refine ⟨mm, m', hR, fun i hi => ?_, fun q n hq i hi v hv' => ?_⟩
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) (sep_comm hQ) hi
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq
  · have hRq := frameR hdq hq
    have hHq := frameH hdq hv'
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq

end Brownfield.S2BXC

#print axioms Brownfield.S2BXC.p1c_done
#print axioms Brownfield.S2BXC.p1c_fault
