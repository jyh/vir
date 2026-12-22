/-
  row 1077, object 3 (PREDICTIONS-SUDO-P1-CHECKED): THE LOOP OF CVE-2021-3156 COMPILED WITH BOUNDS CHECKS, AT THE ADDRESSES WHERE s4/ RAN IT, ON EVERY INPUT, from the cells of the machine before the call to its cells after it. `p1c_ran` names no store, no layout and no term but the program.
  - Part 1: the premises on the code, RanUp.lean's text over the lowering with checks. Part 2: a store of four regions: `from`, `user_args`, the 512 cells in front of `user_args` and M cells behind it, with whatever the machine has in them.
  - Part 3: `p1c_ran`. Part 4: closed calls on the machine of `p1_ran_closed`. Part 5: the program that s4/EmitSudo.lean prints as `origchk` is this one.
-/
import Brownfield.S2B.X86Uc
import Brownfield.S2B.RanUv

namespace Brownfield.S2BRanC
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SU (put vT)
open Brownfield.SP1 (p1Out)
open Brownfield.S2BXC (Held)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS bsR_ffL wfR plR clR sepR lookFr lookUa callR cpu0 called0)
open Brownfield

/-! ## 1. The code -/

section
variable (ilen : X86.Op → Nat) (size k : Int)

def CR : S3.Ctx3 := S3.ctxOf ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base
def PR : X86.Program := S3.lower3 ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base

set_option maxRecDepth 200000 in
/-- 26 instructions stand in front of main; the rest by the bound of BytesBound.lean, which builds no list of instructions. -/
theorem size_bound : Nat.ble (15 * (S3.entryStub (S3.mainAddr (CR ilen size k)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes).length
      + gszB (CR ilen size k) (lower2T Γp (eTyUp size k) []).1
      + ((lower2T Γp (eTyUp size k) []).2.zipIdx.map fun p => gszB (CR ilen size k) p.1.2).sum) (2 ^ 40) = true := by
  by_kernel

theorem bytesR_le (h : ∀ o, ilen o ≤ 15) : S3.bytes (CR ilen size k) (S3.allCode (CR ilen size k) (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) ≤ 2 ^ 40 := by
  have hC : ∀ o, (CR ilen size k).ilen o ≤ 15 := h
  refine Nat.le_trans (bytes_allCode_le hC _ _) (Nat.le_trans ?_ (Nat.le_of_ble_eq_true (size_bound ilen size k)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (bytes_le_len hC _) _) _

theorem hcanonR (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PR ilen size k).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (CR ilen size k) base (S3.allCode (CR ilen size k) (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) := X86.at?_mem_at hi
  have hb0 : base.toNat = 0x200000000000 := by decide
  have hb := bytesR_le ilen size k h
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

set_option maxRecDepth 200000 in
theorem need_main : Nat.ble (S3.needW (lower2T Γp (eTyUp size k) []).1) 2048 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem need_tbl : ((lower2T Γp (eTyUp size k) []).2.all fun x => Nat.ble (S3.needW x.2) 2048) = true := by by_kernel

/-- The entry stub's return point. -/
def stubR : W := base + BitVec.ofNat 64 (S3.bytes (CR ilen size k) (S3.stubHead (CR ilen size k)))

end

/-! ## 2. The store -/

/-- Two stores that the machine holds, apart: it holds their union. -/
theorem held_union {σ₁ σ₂ : Store} {mem : X86.Mem} (h1 : σ₁.WF) (hap : Store.Disj σ₁ σ₂) (h2 : σ₂.WF) (H1 : Held σ₁ mem) (H2 : Held σ₂ mem) : Held (σ₁ ⊎ σ₂) mem := by
  intro q n hq i hi v hv
  have hin : Store.InRegion (q + (i : Int)) q n := by unfold Store.InRegion; omega
  rcases lookupU hq with h | h
  · refine H1 q n h i hi v ?_
    have hm : (q + (i : Int)) ∈ σ₁.H := (h1.domH _).2 ⟨q, n, h, hin⟩
    have e : (σ₁.H ∪ σ₂.H).lookup (q + (i : Int)) = some v := hv
    rwa [Finmap.lookup_union_left hm] at e
  · refine H2 q n h i hi v ?_
    have hm : (q + (i : Int)) ∈ σ₂.H := (h2.domH _).2 ⟨q, n, h, hin⟩
    have e : (σ₁.H ∪ σ₂.H).lookup (q + (i : Int)) = some v := hv
    rwa [Finmap.lookup_union_right (fun hm1 => hap.1 _ hm1 hm)] at e

theorem leftH {σq σf : Store} {a v : Int} (h : σq.H.lookup a = some v) : (σq ⊎ σf).H.lookup a = some v := by
  show (σq.H ∪ σf.H).lookup a = _
  rw [Finmap.lookup_union_left (Finmap.mem_iff.2 ⟨v, h⟩)]
  exact h

theorem held_region {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (h : RegionAt p n f σ) {mem : X86.Mem}
    (H : ∀ i : Nat, i < n → mem.readN (cellAddr (scaleLay p) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (f (p + (i : Int)))) : Held σ mem := by
  intro q m hq i hi v hv
  obtain ⟨rfl, rfl⟩ := region_inv h hq
  rw [h.2, if_pos (by unfold Store.InRegion; omega)] at hv
  rw [H i hi, Option.some.inj hv]

/-- What the machine has in the cells of a region at p. -/
def mc (s : X86.Cpu) (p a : Int) : Int := (s.mem.readN (cellAddr (scaleLay p) (BitVec.ofNat 64 (a - p).toNat)) 8).toInt

theorem mc_at (s : X86.Cpu) (p : Int) (i : Nat) : BitVec.ofInt 64 (mc s p (p + (i : Int))) = s.mem.readN (cellAddr (scaleLay p) (BitVec.ofNat 64 i)) 8 := by
  unfold mc
  rw [show (p + (i : Int) - p).toNat = i by omega, BitVec.ofInt_toInt]

theorem mc_inR (s : X86.Cpu) (p a : Int) : inRange (mc s p a) = true := by
  have h1 := BitVec.le_toInt (s.mem.readN (cellAddr (scaleLay p) (BitVec.ofNat 64 (a - p).toNat)) 8)
  have h2 := BitVec.toInt_lt (x := s.mem.readN (cellAddr (scaleLay p) (BitVec.ofNat 64 (a - p).toNat)) 8)
  have e : mc s p a = (s.mem.readN (cellAddr (scaleLay p) (BitVec.ofNat 64 (a - p).toNat)) 8).toInt := rfl
  rw [inRange, decide_eq_true_eq, e]
  exact ⟨h1, h2⟩

/-- The cells around `user_args`: 512 in front of it and M behind it. -/
def aroundS (Lu M : Nat) (s : X86.Cpu) : Store := regF (ua - 512) 512 (mc s (ua - 512)) ⊎ regF (ua + (Lu : Int)) M (mc s (ua + (Lu : Int)))

section
variable {l : List Nat} {Lu M : Nat} {s : X86.Cpu} (hl : 0 < l.length) (hl2 : l.length ≤ 2 ^ 20) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)

theorem apA : Apart (regF (ua - 512) 512 (mc s (ua - 512))) (regF (ua + (Lu : Int)) M (mc s (ua + (Lu : Int)))) :=
  apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by unfold ua; omega))

include hM in
theorem wfA : (aroundS Lu M s).WF := wf_union (wf_region (by decide) (regF_at _ _ _)) (wf_region hM (regF_at _ _ _)) apA

include hu2 hM2 in
theorem plA : Placed (aroundS Lu M s) :=
  placed_union (placed_region (regF_at _ _ _) (by unfold ua; omega) (by unfold ua; omega)) (placed_region (regF_at _ _ _) (by unfold ua; omega) (by unfold ua; omega))

theorem clA : CellsInR (aroundS Lu M s) := cells_union (cells_region (regF_at _ _ _) fun a _ => mc_inR s _ a) (cells_region (regF_at _ _ _) fun a _ => mc_inR s _ a)

include hM in
theorem heldA : Held (aroundS Lu M s) s.mem :=
  held_union (wf_region (by decide) (regF_at _ _ _)) (disj_of_apart (wf_region (by decide) (regF_at _ _ _)) (wf_region hM (regF_at _ _ _)) apA) (wf_region hM (regF_at _ _ _))
    (held_region (regF_at _ _ _) fun i _ => (mc_at s _ i).symm) (held_region (regF_at _ _ _) fun i _ => (mc_at s _ i).symm)

include hl2 in
theorem apB : Apart (S2BRan.stR l Lu s) (aroundS Lu M s) :=
  apart_union_left
    (apart_union_right (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by unfold fr ua; omega))) (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by unfold fr ua; omega))))
    (apart_union_right (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inr (by omega))) (apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by omega))))

include hl hl2 hu hu2 in
theorem heldR {ret0 : W} (h : Called l Lu ret0 s) : Held (S2BRan.stR l Lu s) s.mem :=
  held_union (wf_region hl (regF_at _ _ _)) (disj_of_apart (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) (S2BRan.apR hl hl2 hu hu2)) (wf_region hu (regF_at _ _ _))
    (held_region (regF_at _ _ _) fun i hi => by
      rw [layFr, h.cells i hi]
      show _ = BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int))
      rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast])
    (held_region (regF_at _ _ _) fun i _ => by
      rw [layUa]
      show _ = BitVec.ofInt 64 ((s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt)
      rw [show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt])

end

/-- A machine that holds a store, for the compiler's theorems. -/
theorem rep_of_held {σ : Store} {mem : X86.Mem} (hw : σ.WF) (hpl : Placed σ) (hc : CellsInR σ) (H : Held σ mem) : VIRBridge.Rep (scaleMem σ) mem (VIRBridge.Live σ scaleLay) := by
  rintro a ⟨p, n, i, hp, hi, rfl⟩
  obtain ⟨v, hv⟩ := Finmap.mem_iff.1 ((hw.domH (p + (i : Int))).2 ⟨p, n, hp, by unfold Store.InRegion; omega⟩)
  rw [H p n hp i hi v hv, (loader_ok hw hpl hc).2 p n hp i hi v hv]

/-- One call, said with other live bytes and the word memory that goes with them: the layout's other fields do not look at them. -/
theorem call_live {stub ret0 : W} {L₁ L₂ : W → Prop} {ρ₀ : List W} {w₁ w₂ : WMem} {s : X86.Cpu} (d : S3.DriverCall (S2BRan.layU stub ret0 L₁) ρ₀ w₁ s)
    (h : VIRBridge.Rep w₂ s.mem L₂) : S3.DriverCall (S2BRan.layU stub ret0 L₂) ρ₀ w₂ s :=
  ⟨d.stopped, d.r14, d.rbx, d.r12, d.rsp, d.ret, d.cb16, d.cb24, h, d.words, d.hi, d.stk⟩

/-- The address of cell i of the region behind `user_args`, counted from `user_args`. -/
theorem behind_addr {Lu i : Nat} (hu2 : Lu ≤ 2 ^ 20) (hi : i ≤ 2 ^ 20) : cellAddr (scaleLay (ua + (Lu : Int))) (BitVec.ofNat 64 i) = cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i)) := by
  have hua : ua = 0x40060000200 := rfl
  have h1 : (scaleLay (ua + (Lu : Int))).toNat = 0x200300001000 + 8 * Lu := by
    rw [scaleLay_toNat (by omega) (by omega)]
    omega
  have h2 : (0x200300001000 : W).toNat = 0x200300001000 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [cellAddr_toNat _ _ (by omega), cellAddr_toNat _ _ (by omega), h1, h2]
  omega

theorem front_addr : scaleLay (ua - 512) = 0x200300000000 := by decide

/-! ## 3. The run -/

/-- **`p1c_ran`: THE LOOP OF CVE-2021-3156, COMPILED WITH BOUNDS CHECKS AND CALLED AS s4/ CALLED IT, ON EVERY INPUT.** l is any list of bytes but the empty one, `size` and k any numbers of the signed 64-bit range, k not 0, `ilen` any table of lengths from 1 to 15, and `user_args` has at least one cell. Nothing is asked of what the arguments say.
The machine comes back to its caller, and one of two things holds. Either one pass over l has a text S for k arguments that fits `user_args`: then the status is that of a normal return, the answer is `user_args`, and S is in it with its last byte made a NUL (S is what the vulnerable loop writes, the right text or not).
Or there is none: then the status is FAULT. In both cases l is still in `from`, and the 512 cells in front of `user_args` and the M cells behind it are as they were: the overflow does not happen. -/
theorem p1c_ran {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hl : 0 < l.length) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    ∃ n, ((X86.runP (PR ilen size k) n s).stopped = false ∧ (X86.runP (PR ilen size k) n s).rip = ret0 ∧ (X86.runP (PR ilen size k) n s).regs.get .rsp = 0x200110100000) ∧
      ((∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ∧
          (X86.runP (PR ilen size k) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200120000008 8 = 0 ∧
          (∀ i : Nat, i < S.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((S.dropLast ++ [0]).getD i 0)) ∧
          ∀ i : Nat, S.length ≤ i → i < Lu → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∨
        ((¬ ∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 1)) ∧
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
  · obtain ⟨n, m', hR, hfr, hA⟩ := S2BXC.p1c_fault ua fr size k Lu l.length (fuS s) (ffL l) hszR hkR hk (by rw [bsR_ffL l hb]; exact hS)
      (S2BRan.stR l Lu s) (aroundS Lu M s) (sepR hl hl2 hu hu2) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen size k) (p := PR ilen size k) (Ly := S2BRan.layU (stubR ilen size k) ret0 (VIRBridge.Live (S2BRan.stR l Lu s ⊎ aroundS Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen size k fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -⟩ := hR
    rw [layFr] at hfr
    refine ⟨n, ⟨r1, r2, r3⟩, .inr ⟨hS, r4⟩, fun i hi => ?_, (around _ hA).1, (around _ hA).2⟩
    rw [hfr i hi]
    show BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int)) = _
    rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]

/-! ## 4. Closed calls, on the machine of `p1_ran_closed`: `from` holds `\` NUL `a` NUL, `user_args` four cells -/

/-- **k = 2, the true number of arguments:** the backslash hides the first NUL, the loop runs out of `from`, and the machine is back with the status FAULT. The cell behind `user_args` is as it was. -/
theorem p1c_closed_fault : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200130000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN (cellAddr 0x200300001000 4) 8 = cpu0.mem.readN (cellAddr 0x200300001000 4) 8 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, hB⟩ := p1c_ran S2BRan.S4.ilen_ok 4 2 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) (by decide) called0
  rcases hor with ⟨S, hS, -⟩ | ⟨-, h4⟩
  · exact absurd (hS.symm.trans (show p1Out [92, 0, 97, 0] (BitVec.ofInt 64 2).toNat = none by decide)) (by simp)
  · exact ⟨n, h2, h4, hB 0 (by decide)⟩

/-- **k = 1:** the loop stays inside, and the wrong text comes back as if all were well: NUL `a` NUL, where the right one is `\` NUL. The checks stop the damage and not the bug. -/
theorem p1c_closed_wrong : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 1) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 1) n cpu0).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR S2BRan.S4.ilen 4 1) n cpu0).mem.readN 0x200300001000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 1) n cpu0).mem.readN 0x200300001008 8 = 97 ∧ (X86.runP (PR S2BRan.S4.ilen 4 1) n cpu0).mem.readN 0x200300001010 8 = 0 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, -⟩ := p1c_ran S2BRan.S4.ilen_ok 4 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) (by decide) called0
  have e : p1Out [92, 0, 97, 0] (BitVec.ofInt 64 1).toNat = some [0, 97, 32] := by decide
  rcases hor with ⟨S, hS, -, h4, h5, -, hc, -⟩ | ⟨hn, -⟩
  · obtain rfl : S = [0, 97, 32] := Option.some.inj (hS.symm.trans e)
    exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)⟩
  · exact (hn ⟨_, e, by decide⟩).elim

/-! ## 5. The program that was printed -/

theorem low_origchk (size k : Int) : S2BRanV.S4E.low "origchk" size k = lower2T Γp (eTyUp size k) [] := by
  unfold S2BRanV.S4E.low
  rw [if_neg (by decide), if_neg (by decide)]

/-- **What EmitSudo.lean prints as `origchk` is the program of `p1c_ran`,** at every `size` and k, with the lengths that it prints by. (There `chk` is true for this name alone.) -/
theorem p1c_prog (size k : Int) : S3.lower3B true S2BRan.S4.ilen (S2BRanV.S4E.low "origchk" size k).2 (S2BRanV.S4E.low "origchk" size k).1 base = PR S2BRan.S4.ilen size k := by
  rw [low_origchk]
  rfl

end Brownfield.S2BRanC

#print axioms Brownfield.S2BRanC.size_bound
#print axioms Brownfield.S2BRanC.p1c_ran
#print axioms Brownfield.S2BRanC.p1c_closed_fault
#print axioms Brownfield.S2BRanC.p1c_closed_wrong
#print axioms Brownfield.S2BRanC.p1c_prog
