/-
  row 1102 (PREDICTIONS-CARES-BEHIND, addendum 1): THE CHECKED NAME WRITER OF c-ares 1.11.0 (CVE-2016-5180) WITH THE NAME RIGHT BEHIND THE BUFFER, IN RAW CELLS: the calls of s4/cares_name_behind.py, from the cells of the machine before the call to its cells after it. `wvc_ran_behind` names no store, no layout and no term but the program.
  - Part 1: a name in cells that begin at any place, and the addresses. Part 2: the machine at the call (`CalledB`): RanUp.lean's `Called` with the name in the cells right behind the buffer's.
  - Part 3: a store of four regions side by side: 512 cells, the buffer, the name with what is behind its NUL, M cells. The call's premise comes from "the machine holds the store" (`rep_of_held`), so nothing here is a copy of `callR`.
  - Part 4: `wvc_ran_behind`: `wvc_done` where the bytes fit, `wvc_fault_any` where they do not. Part 5: a closed call, the CVE's own case: `\.` right behind the two cells that 1.11.0 allots.
  What it does NOT say: anything of the unchecked writer, which on this call puts a 0 on the name's first byte (a test: s4/cares_name_behind.py), or of a name at another place.
-/
import Brownfield.S2B.CaresBehind

namespace Brownfield.S2BRanB
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR)
open Brownfield.CS (enc retC)
open Brownfield.CP (labsLt)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua regF regF_at layUa ffL)
open Brownfield.S2BRanC (held_union held_region leftH mc mc_at mc_inR rep_of_held front_addr)
open Brownfield.S2BRanE (CR PR bytesR_le hcanonR stubR need_main need_tbl ffL_at bsR_name zero_at noZ_name labs_short retC_word encDot)
open Brownfield.S2BXC (Held)
open Brownfield.S2BXR (bsR_move wvc_fault_any)
open Brownfield

/-! ## 1. A name at any place, and the addresses -/

/-- The cells of a name that begins at p. -/
def ffP (p : Int) (l : List Nat) (a : Int) : Int := ((l.getD (a - p).toNat 0 : Nat) : Int)

theorem ffP_fr (p : Int) (l : List Nat) (j : Int) : ffP p l (p + j) = ffL l (fr + j) := by
  show ((l.getD (p + j - p).toNat 0 : Nat) : Int) = ((l.getD (fr + j - fr).toNat 0 : Nat) : Int)
  rw [show p + j - p = j by omega, show fr + j - fr = j by omega]

/-- The address of the cell k of the buffer, or behind it. -/
theorem place_addr {k : Nat} (hk : k ≤ 2 ^ 22) : scaleLay (ua + (k : Int)) = cellAddr 0x200300001000 (BitVec.ofNat 64 k) := by
  have hua : ua = 0x40060000200 := rfl
  have h2 : (0x200300001000 : W).toNat = 0x200300001000 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [cellAddr_toNat _ _ (by omega), scaleLay_toNat (by omega) (by omega), h2]
  omega

/-- The cell i of a region that begins k cells behind the buffer's start. -/
theorem cell_addr {k i : Nat} (hk : k ≤ 2 ^ 22) (hi : i ≤ 2 ^ 22) : cellAddr (scaleLay (ua + (k : Int))) (BitVec.ofNat 64 i) = cellAddr 0x200300001000 (BitVec.ofNat 64 (k + i)) := by
  have hua : ua = 0x40060000200 := rfl
  have h1 : (scaleLay (ua + (k : Int))).toNat = 0x200300001000 + 8 * k := by
    rw [scaleLay_toNat (by omega) (by omega)]
    omega
  have h2 : (0x200300001000 : W).toNat = 0x200300001000 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [cellAddr_toNat _ _ (by omega), cellAddr_toNat _ _ (by omega), h1, h2]
  omega

/-! ## 2. The machine at the call -/

/-- **The machine as s4/cares_name_behind.py has it when it calls the code:** a buffer of Lu cells, whatever they hold, and l in the cells right behind it. The numbers are those of s4/run_cares.c. -/
structure CalledB (l : List Nat) (Lu : Nat) (ret0 : W) (s : X86.Cpu) : Prop where
  stopped : s.stopped = false
  rip : s.rip = 0x200000000000
  r14 : s.regs.get .r14 = 0x200120000000
  rbx : s.regs.get .rbx = 0x200130000000
  r12 : s.regs.get .r12 = 0x2001000FFFE0
  rsp : s.regs.get .rsp = 0x2001100FFFF8
  ret : s.mem.readN 0x2001100FFFF8 8 = ret0
  envLow : s.mem.readN 0x200130000010 8 = 0x200100000000
  stkLow : s.mem.readN 0x200130000018 8 = 0x200110000000
  arg0 : s.mem.readN 0x2001000FFFE0 8 = cellAddr 0x200300001000 (BitVec.ofNat 64 Lu)
  arg1 : s.mem.readN 0x2001000FFFE8 8 = BitVec.ofNat 64 l.length
  arg2 : s.mem.readN 0x2001000FFFF0 8 = 0x200300001000
  arg3 : s.mem.readN 0x2001000FFFF8 8 = BitVec.ofNat 64 Lu
  cells : ∀ i : Nat, i < l.length → s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = BitVec.ofNat 64 (l.getD i 0)

/-- **From the raw cells to the theorems' `DriverCall`,** for every store that the machine holds. -/
theorem callB {l : List Nat} {Lu : Nat} {ret0 : W} {s : X86.Cpu} (hu2 : Lu ≤ 2 ^ 20) {σ : Store} (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (H : Held σ s.mem) (stub : W)
    (h : CalledB l Lu ret0 s) :
    S3.DriverCall (S2BRan.layU stub ret0 (VIRBridge.Live σ scaleLay)) [scaleLay (ua + (Lu : Int)), BitVec.ofNat 64 l.length, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem σ) s where
  stopped := h.stopped
  r14 := h.r14
  rbx := h.rbx
  r12 := h.r12
  rsp := h.rsp
  ret := h.ret
  cb16 := h.envLow
  cb24 := h.stkLow
  rep := rep_of_held hw hpl hcl H
  words := by
    intro j hj
    match j, hj with
    | 0, _ => rw [place_addr (by omega)]; exact h.arg0
    | 1, _ => exact h.arg1
    | 2, _ => rw [layUa]; exact h.arg2
    | 3, _ => exact h.arg3
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by show env0.toNat + 8 * 4 ≤ S2BRan.envTop.toNat; decide
  stk := by show stkLo.toNat + 16 ≤ rsp0.toNat; decide

/-! ## 3. The store -/

/-- The name, and in front of it the buffer. -/
def stB (l : List Nat) (Lu : Nat) (s : X86.Cpu) : Store := regF (ua + (Lu : Int)) l.length (ffP (ua + (Lu : Int)) l) ⊎ regF ua Lu (mc s ua)

/-- The cells around the two: 512 in front of the buffer, and M behind the name's n. -/
def aroundB (n Lu M : Nat) (s : X86.Cpu) : Store := regF (ua - 512) 512 (mc s (ua - 512)) ⊎ regF (ua + ((Lu + n : Nat) : Int)) M (mc s (ua + ((Lu + n : Nat) : Int)))

section
variable {l : List Nat} {n Lu M : Nat} {s : X86.Cpu} (hl : 0 < l.length) (hl2 : l.length ≤ 2 ^ 20) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (hn2 : n ≤ 2 ^ 20) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)

theorem apN : Apart (regF (ua + (Lu : Int)) l.length (ffP (ua + (Lu : Int)) l)) (regF ua Lu (mc s ua)) := apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inr (by omega))

include hl hu in
theorem wfN : (stB l Lu s).WF := wf_union (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) apN

include hl hu in
theorem sepN : (RegionAt (ua + (Lu : Int)) l.length (ffP (ua + (Lu : Int)) l) ∗ RegionAt ua Lu (mc s ua)) (stB l Lu s) :=
  sep_union (disj_of_apart (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) apN) (regF_at _ _ _) (regF_at _ _ _)

include hl2 hu2 in
theorem plN : Placed (stB l Lu s) :=
  placed_union (placed_region (regF_at _ _ _) (by unfold ua; omega) (by unfold ua; omega)) (placed_region (regF_at _ _ _) (by unfold ua; omega) (by unfold ua; omega))

theorem clN (hb : ∀ b ∈ l, b < 256) : CellsInR (stB l Lu s) := by
  refine cells_union (cells_region (regF_at _ _ _) fun a _ => ?_) (cells_region (regF_at _ _ _) fun a _ => mc_inR s _ a)
  have h : l.getD (a - (ua + (Lu : Int))).toNat 0 < 256 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[(a - (ua + (Lu : Int))).toNat]? with
    | none => decide
    | some v => exact hb v (List.mem_of_getElem? h)
  have e : ffP (ua + (Lu : Int)) l a = ((l.getD (a - (ua + (Lu : Int))).toNat 0 : Nat) : Int) := rfl
  rw [inRange, decide_eq_true_eq, e]
  omega

include hl hl2 hu hu2 in
theorem heldN {ret0 : W} (h : CalledB l Lu ret0 s) : Held (stB l Lu s) s.mem :=
  held_union (wf_region hl (regF_at _ _ _)) (disj_of_apart (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) apN) (wf_region hu (regF_at _ _ _))
    (held_region (regF_at _ _ _) fun i hi => by
      rw [cell_addr (by omega) (by omega), h.cells i hi, ffP_fr, ffL_at, BitVec.ofInt_natCast])
    (held_region (regF_at _ _ _) fun i _ => (mc_at s _ i).symm)

theorem apA : Apart (regF (ua - 512) 512 (mc s (ua - 512))) (regF (ua + ((Lu + n : Nat) : Int)) M (mc s (ua + ((Lu + n : Nat) : Int)))) :=
  apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by omega))

include hM in
theorem wfA : (aroundB n Lu M s).WF := wf_union (wf_region (by decide) (regF_at _ _ _)) (wf_region hM (regF_at _ _ _)) apA

include hu2 hn2 hM2 in
theorem plA : Placed (aroundB n Lu M s) :=
  placed_union (placed_region (regF_at _ _ _) (by unfold ua; omega) (by unfold ua; omega)) (placed_region (regF_at _ _ _) (by unfold ua; omega) (by unfold ua; omega))

theorem clA : CellsInR (aroundB n Lu M s) := cells_union (cells_region (regF_at _ _ _) fun a _ => mc_inR s _ a) (cells_region (regF_at _ _ _) fun a _ => mc_inR s _ a)

include hM in
theorem heldA : Held (aroundB n Lu M s) s.mem :=
  held_union (wf_region (by decide) (regF_at _ _ _)) (disj_of_apart (wf_region (by decide) (regF_at _ _ _)) (wf_region hM (regF_at _ _ _)) apA) (wf_region hM (regF_at _ _ _))
    (held_region (regF_at _ _ _) fun i _ => (mc_at s _ i).symm) (held_region (regF_at _ _ _) fun i _ => (mc_at s _ i).symm)

/-- The four regions lie side by side. -/
theorem apB : Apart (stB l Lu s) (aroundB l.length Lu M s) :=
  apart_union_left
    (apart_union_right (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inr (by omega))) (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by omega))))
    (apart_union_right (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inr (by omega))) (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by omega))))

include hu2 hn2 hM hM2 in
/-- What `Held` says of the cells around the two. -/
theorem around_cells {mem : X86.Mem} (H : Held (aroundB n Lu M s) mem) :
    (∀ i : Nat, i < 512 → mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + n + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + n + i))) 8 := by
  have djA := disj_of_apart (wf_region (by decide) (regF_at (ua - 512) 512 (mc s (ua - 512)))) (wf_region hM (regF_at (ua + ((Lu + n : Nat) : Int)) M (mc s (ua + ((Lu + n : Nat) : Int))))) apA
  constructor
  · intro i hi
    have hin : Store.InRegion (ua - 512 + (i : Int)) (ua - 512) 512 := by unfold Store.InRegion; omega
    have hv := leftH (σq := regF (ua - 512) 512 (mc s (ua - 512))) (σf := regF (ua + ((Lu + n : Nat) : Int)) M (mc s (ua + ((Lu + n : Nat) : Int)))) (a := ua - 512 + (i : Int))
      (v := mc s (ua - 512) (ua - 512 + (i : Int))) (by rw [(regF_at _ _ _).2, if_pos hin])
    have e := H (ua - 512) 512 (lookupR_left (region_lookup (regF_at _ _ _))) i hi _ hv
    rw [mc_at, front_addr] at e
    exact e
  · intro i hi
    have hin : Store.InRegion (ua + ((Lu + n : Nat) : Int) + (i : Int)) (ua + ((Lu + n : Nat) : Int)) M := by unfold Store.InRegion; omega
    have hv := S2BXC.frameH djA (a := ua + ((Lu + n : Nat) : Int) + (i : Int)) (v := mc s (ua + ((Lu + n : Nat) : Int)) (ua + ((Lu + n : Nat) : Int) + (i : Int)))
      (by rw [(regF_at _ _ _).2, if_pos hin])
    have e := H (ua + ((Lu + n : Nat) : Int)) M (S2BXC.frameR djA (region_lookup (regF_at _ _ _))) i hi _ hv
    rw [mc_at, cell_addr (by omega) (by omega)] at e
    exact e

end

/-! ## 4. The run -/

/-- **`wvc_ran_behind`: THE NAME WRITER OF c-ares 1.11.0, COMPILED WITH BOUNDS CHECKS, WITH THE NAME RIGHT BEHIND THE BUFFER, ON EVERY NAME.** nm is any list of bytes without a NUL, r any bytes behind its NUL, `ilen` any table of lengths from 1 to 15; the buffer has Lu cells, one at least, and the name begins in the cell behind them; the buffer, the name with r, and the M cells behind it have at most 2^20 cells each.
The machine comes back to its caller, and one of two things holds, by the bytes that the specification `enc` writes for the name. They fit the buffer: then the status is that of a normal return, the answer is their number, or 4294967295 where the name is refused, they stand in the buffer from its start, and its other cells are as they were. Or they do not fit: then the status is FAULT, and the buffer is full with the first of them.
In both cases the name with everything behind it, the 512 cells in front of the buffer and the M cells behind the name are as they were. -/
theorem wvc_ran_behind {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : CalledB (nm ++ 0 :: r) Lu ret0 s) :
    ∃ n, ((X86.runP (PR ilen) n s).stopped = false ∧ (X86.runP (PR ilen) n s).rip = ret0 ∧ (X86.runP (PR ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (((enc nm).1.length ≤ Lu ∧ (X86.runP (PR ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
          (X86.runP (PR ilen) n s).mem.readN 0x200120000000 8 = (if (enc nm).2 = true then BitVec.ofNat 64 (enc nm).1.length else 0xFFFFFFFF) ∧
          (∀ i : Nat, i < (enc nm).1.length → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
          (∀ i : Nat, (enc nm).1.length ≤ i → i < Lu → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8)) ∨
        (Lu < (enc nm).1.length ∧ (X86.runP (PR ilen) n s).mem.readN 0x200130000000 8 = 1 ∧
          ∀ i : Nat, i < Lu → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0))) ∧
      (∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0)) ∧
      (∀ i : Nat, i < 512 → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + (nm ++ 0 :: r).length + i))) 8 =
        s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + (nm ++ 0 :: r).length + i))) 8 := by
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hl : 0 < (nm ++ 0 :: r).length := by omega
  have hb : ∀ b ∈ nm ++ 0 :: r, b < 256 := by
    intro b hb
    rcases List.mem_append.1 hb with h1 | h1
    · exact (h0 b h1).2
    · rcases List.mem_cons.1 h1 with e | h1
      · rw [e]; decide
      · exact hr b h1
  have hbs : bsR (ua + (Lu : Int)) (ffP (ua + (Lu : Int)) (nm ++ 0 :: r)) (nm.length : Int) 0 = nm :=
    (bsR_move (ffP_fr (ua + (Lu : Int)) (nm ++ 0 :: r)) (nm.length : Int) 0).trans (bsR_name nm (0 :: r) fun b hb => (h0 b hb).2)
  have hzero : BitVec.ofInt 8 (ffP (ua + (Lu : Int)) (nm ++ 0 :: r) (ua + (Lu : Int) + (nm.length : Int))) = 0 := by
    rw [ffP_fr]
    exact zero_at nm r
  have hnz : NoZ (ua + (Lu : Int)) (ffP (ua + (Lu : Int)) (nm ++ 0 :: r)) (nm.length : Int) := by
    intro j hj0 hj
    rw [ffP_fr]
    exact noZ_name nm r h0 j hj0 hj
  have w1 := wfN (l := nm ++ 0 :: r) (Lu := Lu) (s := s) hl hu
  have w2 := wfA (n := (nm ++ 0 :: r).length) (Lu := Lu) (s := s) hM
  have ap := apB (l := nm ++ 0 :: r) (Lu := Lu) (M := M) (s := s)
  have dj := disj_of_apart w1 w2 ap
  have hw := wf_union w1 w2 ap
  have hpl := placed_union (plN (s := s) hl2 hu2) (plA (Lu := Lu) (M := M) (s := s) hu2 hl2 hM2)
  have hcl := cells_union (clN (Lu := Lu) (s := s) hb) (clA (n := (nm ++ 0 :: r).length) (Lu := Lu) (M := M) (s := s))
  have hH := held_union w1 dj w2 (heldN hl hl2 hu hu2 h) (heldA (n := (nm ++ 0 :: r).length) (Lu := Lu) (M := M) (s := s) hM)
  have hlo : ∀ p n, (stB (nm ++ 0 :: r) Lu s ⊎ aroundB (nm ++ 0 :: r).length Lu M s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases lookupU hp with hp | hp <;> rcases lookupU hp with hp | hp <;> obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp <;> unfold fr ua <;> omega
  have hbytes := bytesR_le ilen fun o => (hlen o).2
  have hfR : (stB (nm ++ 0 :: r) Lu s ⊎ aroundB (nm ++ 0 :: r).length Lu M s).R.lookup (ua + (Lu : Int)) = some (nm ++ 0 :: r).length :=
    lookupR_left (lookupR_left (region_lookup (regF_at _ _ _)))
  have huR : (stB (nm ++ 0 :: r) Lu s ⊎ aroundB (nm ++ 0 :: r).length Lu M s).R.lookup ua = some Lu :=
    lookupR_left (lookupR_right (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) apN (region_lookup (regF_at _ _ _)))
  have hD := callB hu2 hw hpl hcl hH (stubR ilen) h
  have hnm := Nat.le_of_ble_eq_true need_main
  have hnt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ 2048 := fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 need_tbl x hx)
  have hE : 8 * 46 ≤ env0.toNat - envLo.toNat := by decide
  have hT : 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat := by decide
  have hzL : (nm.length : Int) < ((nm ++ 0 :: r).length : Int) := by omega
  have hlab : labsLt (2 ^ 31) (bsR (ua + (Lu : Int)) (ffP (ua + (Lu : Int)) (nm ++ 0 :: r)) (nm.length : Int) 0) := by
    rw [hbs]
    exact labs_short (2 ^ 31) nm.length nm (Nat.le_refl _) (by omega)
  by_cases hL : (enc nm).1.length ≤ Lu
  · obtain ⟨n, σ', ws, m', hR, hv, hua, hfr, hA⟩ := S2BXE.wvc_done ua (ua + (Lu : Int)) (nm.length : Int) Lu (nm ++ 0 :: r).length (mc s ua) (ffP (ua + (Lu : Int)) (nm ++ 0 :: r)) (by omega) hzL hzero hnz hlab
      (by rw [hbs]; omega) (stB (nm ++ 0 :: r) Lu s) (aroundB (nm ++ 0 :: r).length Lu M s) (sepN hl hu) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen) (p := PR ilen) (Ly := S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (stB (nm ++ 0 :: r) Lu s ⊎ aroundB (nm ++ 0 :: r).length Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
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
    have hc := around_cells hu2 hl2 hM hM2 hA
    have hput : ∀ i : Nat, i < Lu → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 =
        BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((enc nm).1.length : Int) then (((enc nm).1.getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int) else mc s ua (ua + (i : Int))) := by
      intro i hi
      rw [hua i hi, hbs]
      first | done | rfl
    refine ⟨n, ⟨r1, r2, r3⟩, .inl ⟨hL, r4, ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩, fun i hi => ?_, hc.1, hc.2⟩
    · exact Eq.trans (hW 0 (show 0 < 1 by decide)) (retC_word (enc nm) (by omega))
    · rw [hput i (by omega), if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
    · rw [hput i h2, if_neg (by omega), mc_at, layUa]
    · have e := hfr i hi
      rw [cell_addr (by omega) (by omega), ffP_fr, ffL_at, BitVec.ofInt_natCast] at e
      exact e
  · obtain ⟨n, m', hR, hA, hfr, hua⟩ := wvc_fault_any ua (ua + (Lu : Int)) (nm.length : Int) Lu (nm ++ 0 :: r).length (mc s ua) (ffP (ua + (Lu : Int)) (nm ++ 0 :: r)) (by omega) hzL hzero hnz hlab
      (by rw [hbs]; omega) (stB (nm ++ 0 :: r) Lu s) (aroundB (nm ++ 0 :: r).length Lu M s) (sepN hl hu) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen) (p := PR ilen) (Ly := S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (stB (nm ++ 0 :: r) Lu s ⊎ aroundB (nm ++ 0 :: r).length Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -⟩ := hR
    have hc := around_cells hu2 hl2 hM hM2 hA
    rw [layUa, hbs] at hua
    refine ⟨n, ⟨r1, r2, r3⟩, .inr ⟨by omega, r4, hua⟩, fun i hi => ?_, hc.1, hc.2⟩
    have e := hfr i hi
    rw [cell_addr (by omega) (by omega), ffP_fr, ffL_at, BitVec.ofInt_natCast] at e
    exact e

/-! ## 5. The CVE's own case -/

/-- A machine as s4/cares_name_behind.py has it: a buffer of two cells, which is what 1.11.0 allots for `\.`, and `\.` with its NUL in the three cells behind it. The buffer and the cell behind the name hold run_cares.c's pattern. -/
def cpuB : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200300001010 8 |>.writeN 0x2001000FFFE8 3 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 2 8
      |>.writeN 0x200300001000 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200300001008 0xA5A5A5A5A5A5A5A5 8
      |>.writeN 0x200300001010 92 8 |>.writeN 0x200300001018 46 8 |>.writeN 0x200300001020 0 8 |>.writeN 0x200300001028 0xA5A5A5A5A5A5A5A5 8 }

theorem calledB2 : CalledB ([92, 46] ++ 0 :: []) 2 0x500000 cpuB where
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

/-- **`\.` right behind the two cells that 1.11.0 allots:** the machine is back with the status FAULT, the two cells hold 1 and 46, the length and the dot, and the name is 92, 46, 0 as before, with the pattern in the cell behind it. -/
theorem wvc_closed_behind : ∃ n, (X86.runP (PR S2BRan.S4.ilen) n cpuB).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200130000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001008 8 = 46 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001010 8 = 92 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001018 8 = 46 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001020 8 = 0 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuB).mem.readN 0x200300001028 8 = 0xA5A5A5A5A5A5A5A5 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, hN, -, hB⟩ := wvc_ran_behind S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 2 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledB2
  rw [encDot] at hor
  rcases hor with ⟨hc, -⟩ | ⟨-, h4, hu⟩
  · exact absurd hc (by decide)
  · exact ⟨n, h2, h4, hu 0 (by decide), hu 1 (by decide), hN 0 (by decide), hN 1 (by decide), hN 2 (by decide), (hB 0 (by decide)).trans (by decide +kernel)⟩

end Brownfield.S2BRanB

#print axioms Brownfield.S2BRanB.callB
#print axioms Brownfield.S2BRanB.wvc_ran_behind
#print axioms Brownfield.S2BRanB.wvc_closed_behind
