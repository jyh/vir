/-
  row 1082, step 3 (PREDICTIONS-CARES-CHECKED): THE NAME WRITER OF c-ares 1.11.0 (CVE-2016-5180), COMPILED WITH BOUNDS CHECKS (`lower3`), IN A BUFFER OF ANY SIZE. For any name that is a C string with labels shorter than 2^31 bytes, in any store around the two buffers:
  - `wvc_done`: where the bytes that `enc` writes fit the buffer, the machine returns the length or -1, the buffer holds them, and the name and every cell of the store around are as they were;
  - `wvc_fault`: where they do not fit, the machine comes back with the status FAULT, and every cell of the store around is as it was.
  The premises on the store, the code, the layout and the call are those of `cares_p1_x86_value_tight_reaches`, with the program with checks in the place of the one without. `wvc_fault` has one more: the name does not lie in the first |out| cells from the buffer's start (`hap`; CaresFault.lean says why).
  What `wvc_fault` does NOT say: what the buffer holds then, and that the name is as it was (`small_faults_closed` speaks of the cells outside of both).
-/
import Brownfield.S2B.CaresFault

namespace Brownfield.S2BXE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR put)
open Brownfield.CS (bv32 enc retC)
open Brownfield.CP (labsLt)
open Brownfield

/-- The machine holds the cells of σ, each at its address. (X86Uc.lean's `Held`, `frameR` and `frameH`, copied: to import that file would bring sudo's.) -/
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

/-- **THE FIRST END:** the bytes fit. -/
theorem wvc_done (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln) (hqR : (σ ⊎ σf).R.lookup q0 = some Lq)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOf ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base)
    (hp : p = S3.lower3 ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γw eTyW []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a)
    (hEnv : 8 * 46 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :
    ∃ mm, ∃ σ' ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γw eTyW []).2 scaleLay σ' wvTr (valOf (bv32 (retC (enc (bsR name fn z 0))))) ws ∧
          (∀ i : Nat, i < Lq → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay q0) (BitVec.ofNat 64 i)) 8 =
            BitVec.ofInt 64 ((put q0 (enc (bsR name fn z 0)).1 fq) (q0 + (i : Int)))) ∧
          (∀ i : Nat, i < Ln → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay name) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (fn (name + (i : Int)))) ∧
          Held σf (X86.runP p mm cpu).mem := by
  obtain ⟨a, w, σ', hs, hwv⟩ := wv_typed_halts_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hw
  have h := S3.B.G.compile_x86_checked_mem Γw [true, true] eTyW wvTr [.const (.cap name), .const (.cap q0)] _
    wv_typedB wv_wfB wv_fnOk wv_ok2 (wv_hlen name q0) (wv_good name q0)
    wv_hT (envRel_cap2 hnR hqR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (wv_srcInRange_typed name q0 Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) a σ' w hs hwv
  obtain ⟨mm, ws, m', hR, hv, -, hm', hRR⟩ := WRD.left_of_noRes h (RT.roomy_noRes ev_roomy rfl hEnv hStk)
  obtain ⟨hval, σq, hdq, hσ', hQ⟩ := wv_value_typed_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hw a w σ' hs hwv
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

/-- **THE SECOND END:** the bytes do not fit. The overflow of the CVE stops here. -/
theorem wvc_fault (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hlong : (Lq : Int) < ((enc (bsR name fn z 0)).1.length : Int))
    (hap : name + (Ln : Int) ≤ q0 ∨ q0 + ((enc (bsR name fn z 0)).1.length : Int) ≤ name)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln) (hqR : (σ ⊎ σf).R.lookup q0 = some Lq)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOf ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base)
    (hp : p = S3.lower3 ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γw eTyW []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a)
    (hEnv : 8 * 46 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :
    ∃ mm, ∃ m', S3.R3 C p Ly (.fault, m') (X86.runP p mm cpu) ∧ Held σf (X86.runP p mm cpu).mem := by
  obtain ⟨S, hS, hF, hSR, hSH⟩ := CFT.wv_fault_small q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hlong hap σ σf hP
  have h := S3.B.G.compile_x86_checked_fault Γw [true, true] eTyW wvTr [.const (.cap name), .const (.cap q0)] _
    wv_typedB wv_wfB wv_fnOk wv_ok2 (wv_hlen name q0) (wv_good name q0)
    wv_hT (envRel_cap2 hnR hqR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (wv_srcInRange_typed name q0 Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) S hS hF
  obtain ⟨mm, m', hR, -, hm', hRR⟩ := WRD.left_of_noRes h (RT.roomy_noRes ev_roomy rfl hEnv hStk)
  refine ⟨mm, m', hR, fun q n hq i hi v hv' => ?_⟩
  have hb : ∀ f x n', (∃ P : Assn, (P ∗ RegionAt x n' f) σ) → ¬ Store.InRegion (q + (i : Int)) x n' := by
    rintro f x n' ⟨P, hx⟩ hin
    exact hd.1 _ (Finmap.mem_iff.2 ⟨_, CFT.right_H hx hin⟩) (Finmap.mem_iff.2 ⟨v, hv'⟩)
  have hRq : S.2.R.lookup q = some n := by
    rw [hSR]
    exact frameR hd hq
  have hHq : S.2.H.lookup (q + (i : Int)) = some v :=
    (hSH _ (hb fn name Ln ⟨_, sep_comm hP⟩) (hb fq q0 Lq ⟨_, hP⟩)).trans (frameH hd hv')
  exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq

end Brownfield.S2BXE

#print axioms Brownfield.S2BXE.wvc_done
#print axioms Brownfield.S2BXE.wvc_fault
