/-
  row 1085, steps 2 and 3 (PREDICTIONS-CARES-NAME): THE NAME IS AS IT WAS WHEN THE CHECKED NAME WRITER OF c-ares 1.11.0 (CVE-2016-5180) ENDS IN FAULT. X86EvChk.lean and RanEvc.lean say it of the cells around the two buffers and not of the name.
  - Part 1: the reading of ReadOnly.lean, run by the kernel on the writer's code (`wv_ck`): none of its stores goes through the name's pointer. (That all 6 go through the place of the loop's argument that holds the buffer's is what tools/cares_pointer_places.py reads out of the text.) It says no of the buffer (`wv_ck_buffer`).
  - Part 2: `wv_name_kept`: in every state that a run of the writer reaches the name's cells are as they were. Nothing is asked of the room, of the labels or of a NUL. `wvc_fault_name`: `wvc_fault` with the name.
  - Part 3: `wvc_ran_name`: `wvc_ran` with the name in both cases, and a closed call.
  `wvc_fault_name` and `wvc_ran_name` are the texts of the two older theorems, put in by a script; only what speaks of the name is new.
  What it does NOT say: what the buffer holds at a FAULT.
-/
import Brownfield.ReadOnly
import Brownfield.S2B.RanEvc

namespace Brownfield.S2BXN
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR put)
open Brownfield.CS (bv32 enc retC)
open Brownfield.CP (labsLt)
open Brownfield
open Brownfield.S2BXE (Held frameR frameH)
open Brownfield.RDO (Sh Has ckP EnvOk nil_sh cons_sh source_ro)

/-! ## 1. The reading -/

/-- The loop's argument, eleven values: the seventh is the buffer's pointer, which is not the name's. -/
def wvL : Sh := .pair .any (.pair .any (.pair .any (.pair .any (.pair .any (.pair .any (.pair .clean .any))))))

set_option maxRecDepth 200000 in
theorem wv_ck : ckP wvL [.any, .clean] (lowerT eTyW) = true := by
  rw [lift_tyW]
  by_kernel

set_option maxRecDepth 200000 in
/-- The same reading for the buffer's pointer, with the name's as the one that is not it: refused, for the writer writes there. -/
theorem wv_ck_buffer : ckP (.pair .any (.pair .any (.pair .any (.pair .any (.pair .any (.pair .any (.pair .any (.pair .clean .any)))))))) [.clean, .any] (lowerT eTyW) = false := by
  rw [lift_tyW]
  by_kernel

/-! ## 2. Every state, and the machine at a FAULT -/

/-- **The writer never changes the name.** From any store with sound regions in which `name` is a region of Ln cells, and `q0` another pointer: in every state that a run reaches those cells are as they were. -/
theorem wv_name_kept (q0 name : Int) (Ln : Nat) (hne : q0 ≠ name) {σ : Store} (hw : Store.WF σ) (hnR : σ.R.lookup name = some Ln) :
    ∀ S, Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ) S →
      S.2.R = σ.R ∧ ∀ i : Nat, i < Ln → S.2.H.lookup (name + (i : Int)) = σ.H.lookup (name + (i : Int)) := by
  have hΓ : ∀ B, EnvOk B name [.any, .clean] ([.const (.cap name), .const (.cap q0)].map valOf) := by
    intro B
    have h1 : Has B name .clean (VIRC.Val.const (.cap q0)) := by
      show VIRC.Val.const (.cap q0) ≠ VIRC.Val.const (.cap name)
      intro e
      injection e with e
      injection e with e
      exact hne e
    show EnvOk B name [.any, .clean] [VIRC.Val.const (.cap name), VIRC.Val.const (.cap q0)]
    exact cons_sh (cons_sh nil_sh h1) True.intro
  exact source_ro eTyW _ 2 wv_wfB wv_fnOk rfl (wv_good name q0) wv_ck hΓ hw hnR

/-- **`wvc_fault` with the name:** the bytes do not fit, the machine ends in FAULT, and the caller's other cells and the name are as they were. -/
theorem wvc_fault_name (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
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
    ∃ mm, ∃ m', S3.R3 C p Ly (.fault, m') (X86.runP p mm cpu) ∧ Held σf (X86.runP p mm cpu).mem ∧
      ∀ i : Nat, i < Ln → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay name) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (fn (name + (i : Int))) := by
  obtain ⟨S, hS, hF, hSR, hSH⟩ := CFT.wv_fault_small q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hlong hap σ σf hP
  have h := S3.B.G.compile_x86_checked_fault Γw [true, true] eTyW wvTr [.const (.cap name), .const (.cap q0)] _
    wv_typedB wv_wfB wv_fnOk wv_ok2 (wv_hlen name q0) (wv_good name q0)
    wv_hT (envRel_cap2 hnR hqR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (wv_srcInRange_typed name q0 Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) S hS hF
  obtain ⟨mm, m', hR, -, hm', hRR⟩ := WRD.left_of_noRes h (RT.roomy_noRes ev_roomy rfl hEnv hStk)
  refine ⟨mm, m', hR, fun q n hq i hi v hv' => ?_, fun i hi => ?_⟩
  · have hb : ∀ f x n', (∃ P : Assn, (P ∗ RegionAt x n' f) σ) → ¬ Store.InRegion (q + (i : Int)) x n' := by
      rintro f x n' ⟨P, hx⟩ hin
      exact hd.1 _ (Finmap.mem_iff.2 ⟨_, CFT.right_H hx hin⟩) (Finmap.mem_iff.2 ⟨v, hv'⟩)
    have hRq : S.2.R.lookup q = some n := by
      rw [hSR]
      exact frameR hd hq
    have hHq : S.2.H.lookup (q + (i : Int)) = some v :=
      (hSH _ (hb fn name Ln ⟨_, sep_comm hP⟩) (hb fq q0 Lq ⟨_, hP⟩)).trans (frameH hd hv')
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq
  · have hin : Store.InRegion (name + (i : Int)) name Ln := ⟨by omega, by omega⟩
    have hRn : S.2.R.lookup name = some Ln := by
      rw [hSR]
      exact hnR
    have hk := (wv_name_kept q0 name Ln (by omega) hw hnR S hS).2 i hi
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRn hi (hk.trans (CFT.left_H (CFT.right_H (sep_comm hP) hin)))

end Brownfield.S2BXN

namespace Brownfield.S2BRanE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsN bsR byt)
open Brownfield.CS (enc retC lab_len)
open Brownfield.CP (labsLt)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS wfR plR clR sepR lookFr lookUa callR)
open Brownfield.S2BRanC (aroundS wfA plA clA heldA apB heldR held_union leftH mc mc_at rep_of_held call_live behind_addr front_addr)
open Brownfield

/-! ## 3. From raw cells to raw cells -/

/-- **`wvc_ran_name`: `wvc_ran` with the name.** The premises are those of `wvc_ran`. The machine comes back to its caller; the bytes fit, and it returns them, or they do not, and the status is FAULT; and in both cases the name with everything behind it, the 512 cells in front of the buffer and the M cells behind it are as they were. So a call changes no cell of these but the buffer's own. -/
theorem wvc_ran_name {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (nm ++ 0 :: r) Lu ret0 s) :
    ∃ n, ((X86.runP (PR ilen) n s).stopped = false ∧ (X86.runP (PR ilen) n s).rip = ret0 ∧ (X86.runP (PR ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (((enc nm).1.length ≤ Lu ∧ (X86.runP (PR ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
          (X86.runP (PR ilen) n s).mem.readN 0x200120000000 8 = (if (enc nm).2 = true then BitVec.ofNat 64 (enc nm).1.length else 0xFFFFFFFF) ∧
          (∀ i : Nat, i < (enc nm).1.length → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
          (∀ i : Nat, (enc nm).1.length ≤ i → i < Lu → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8)) ∨
        (Lu < (enc nm).1.length ∧ (X86.runP (PR ilen) n s).mem.readN 0x200130000000 8 = 1)) ∧
      (∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0)) ∧
      (∀ i : Nat, i < 512 → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 := by
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hl : 0 < (nm ++ 0 :: r).length := by omega
  have hb : ∀ b ∈ nm ++ 0 :: r, b < 256 := by
    intro b hb
    rcases List.mem_append.1 hb with h1 | h1
    · exact (h0 b h1).2
    · rcases List.mem_cons.1 h1 with e | h1
      · rw [e]; decide
      · exact hr b h1
  have hbs := bsR_name nm (0 :: r) fun b hb => (h0 b hb).2
  have w1 := wfR (s := s) hl hl2 hu hu2
  have w2 := wfA (Lu := Lu) (s := s) hM
  have ap := apB (l := nm ++ 0 :: r) (Lu := Lu) (M := M) (s := s) hl2
  have dj := disj_of_apart w1 w2 ap
  have hw := wf_union w1 w2 ap
  have hpl := placed_union (plR (s := s) hl hl2 hu hu2) (plA (Lu := Lu) (M := M) (s := s) hu2 hM2)
  have hcl := cells_union (clR (s := s) hl hl2 hu hu2 hb) (clA (Lu := Lu) (M := M) (s := s))
  have hH := held_union w1 dj w2 (heldR hl hl2 hu hu2 h) (heldA (Lu := Lu) (M := M) (s := s) hM)
  have hlo : ∀ p n, (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases lookupU hp with hp | hp
    · rcases S2BRan.inv hl hl2 hu hu2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Int.le_refl _
      · unfold fr ua; omega
    · rcases lookupU hp with hp | hp
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
  have hbytes := bytesR_le ilen fun o => (hlen o).2
  have hfR := lookupR_left (σ₂ := aroundS Lu M s) (lookFr (s := s) hl hl2 hu hu2)
  have huR := lookupR_left (σ₂ := aroundS Lu M s) (lookUa (s := s) hl hl2 hu hu2)
  have hD : S3.DriverCall (S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 (nm ++ 0 :: r).length, scaleLay ua, BitVec.ofNat 64 Lu]
      (scaleMem (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s)) s := by
    have d := callR hl hl2 hu hu2 hb (stubR ilen) h
    exact call_live d (rep_of_held hw hpl hcl hH)
  have hnm := Nat.le_of_ble_eq_true need_main
  have hnt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ 2048 := fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 need_tbl x hx)
  have hE : 8 * 46 ≤ env0.toNat - envLo.toNat := by decide
  have hT : 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat := by decide
  have hzL : (nm.length : Int) < ((nm ++ 0 :: r).length : Int) := by omega
  have hlab : labsLt (2 ^ 31) (bsR fr (ffL (nm ++ 0 :: r)) (nm.length : Int) 0) := by
    rw [hbs]
    exact labs_short (2 ^ 31) nm.length nm (Nat.le_refl _) (by omega)
  by_cases hL : (enc nm).1.length ≤ Lu
  · obtain ⟨n, σ', ws, m', hR, hv, hua, hfr, hA⟩ := S2BXE.wvc_done ua fr (nm.length : Int) Lu (nm ++ 0 :: r).length (fuS s) (ffL (nm ++ 0 :: r)) (by omega) hzL (zero_at nm r) (noZ_name nm r h0) hlab
      (by rw [hbs]; omega) (S2BRan.stR (nm ++ 0 :: r) Lu s) (aroundS Lu M s) (sepR hl hl2 hu hu2) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen) (p := PR ilen) (Ly := S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    rw [hbs] at hv
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
    have hv' : VIRC.B.VRel (lower2T Γw eTyW []).2 scaleLay σ' (Ty.base (BTy.bits .w32)) (Val.const (.bits .w32 (retC (enc nm)))) ws := hv
    have hws : ws = [(retC (enc nm)).setWidth 64] := by
      cases hv' with
      | bits => rfl
    subst hws
    rw [layUa] at hua
    rw [layFr] at hfr
    have hc := around_cells hu2 hM hM2 hA
    have hput : ∀ i : Nat, i < Lu → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 =
        BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((enc nm).1.length : Int) then (((enc nm).1.getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int)
          else (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) := by
      intro i hi
      rw [hua i hi, hbs]
      first | done | rfl
    refine ⟨n, ⟨r1, r2, r3⟩, .inl ⟨hL, r4, ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩, fun i hi => ?_, hc.1, hc.2⟩
    · exact Eq.trans (hW 0 (show 0 < 1 by decide)) (retC_word (enc nm) (by omega))
    · rw [hput i (by omega), if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
    · rw [hput i h2, if_neg (by omega), show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
    · rw [hfr i hi, ffL_at, BitVec.ofInt_natCast]
  · obtain ⟨n, m', hR, hA, hfr⟩ := S2BXN.wvc_fault_name ua fr (nm.length : Int) Lu (nm ++ 0 :: r).length (fuS s) (ffL (nm ++ 0 :: r)) (by omega) hzL (zero_at nm r) (noZ_name nm r h0) hlab
      (by rw [hbs]; omega) (Or.inl (by unfold fr ua; omega)) (S2BRan.stR (nm ++ 0 :: r) Lu s) (aroundS Lu M s) (sepR hl hl2 hu hu2) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen) (p := PR ilen) (Ly := S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -⟩ := hR
    have hc := around_cells hu2 hM hM2 hA
    rw [layFr] at hfr
    refine ⟨n, ⟨r1, r2, r3⟩, .inr ⟨by omega, r4⟩, fun i hi => ?_, hc.1, hc.2⟩
    rw [hfr i hi, ffL_at, BitVec.ofInt_natCast]

/-- **`\.` in the two cells that 1.11.0 allots:** the status is FAULT, and the name's cells hold `\`, the dot and the NUL. -/
theorem wvc_closed_name : ∃ n, (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).mem.readN 0x200130000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).mem.readN 0x200200001000 8 = 92 ∧ (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).mem.readN 0x200200001008 8 = 46 ∧
    (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).mem.readN 0x200200001010 8 = 0 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, hN, -, -⟩ := wvc_ran_name S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 2 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledD2
  rw [encDot] at hor
  rcases hor with ⟨hc, -⟩ | ⟨-, h4⟩
  · exact absurd hc (by decide)
  · exact ⟨n, h2, h4, hN 0 (by decide), hN 1 (by decide), hN 2 (by decide)⟩

end Brownfield.S2BRanE

#print axioms Brownfield.S2BXN.wv_ck
#print axioms Brownfield.S2BXN.wv_ck_buffer
#print axioms Brownfield.S2BXN.wv_name_kept
#print axioms Brownfield.S2BXN.wvc_fault_name
#print axioms Brownfield.S2BRanE.wvc_ran_name
#print axioms Brownfield.S2BRanE.wvc_closed_name
