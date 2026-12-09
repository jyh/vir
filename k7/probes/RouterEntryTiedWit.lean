/-
  STATUS row 680, family W7 (row 675's zero-check: K7.router_entry had no closed instance, and compile_entry_run, compile_entry,
  compile_x86_provedS and compile_x86S hang on it). ONE closed program holding the decider dF's checked code, F's unchecked code,
  the entry loop at H and F's call at H₂, from the zero world's loader image at the loop head. KSWit.lean's layout, loop-head
  state and zero world, verbatim, then W7. A probe: outside every default build target, checked per file.
-/
import K7.DriverKS
import K7.RouterEntry
import K7.RouterTiedProved

namespace K7
namespace KW
open VIRL1 VIRL2 VIRC K5

/-- The loop head H = 0x500000 − 5, so ret0 = H + 5 is RouterConcrete's 0x500000. lower3's code at 0x400000 must end below it
    (bytes ≤ KB), and the loop occupies [H, H + 136). -/
def HW : W := 0x4FFFFB
/-- The loop's exit target X: any canonical word; nothing is placed there. -/
def XW : W := 0x5F000
/-- The largest code size whose last byte stays below HW. -/
def KB : Nat := HW.toNat - 0x400001
/-- brownfield X86Concrete's ilen15 and base0 (as RouterConcrete's R3). -/
def ilenR : X86.Op → Nat := fun _ => 15
def baseR : W := 0x400000

/-! ## The placement, ported from RouterConcrete R1-R2 -/

/-- The router's placement (RouterConcrete's layR): layU's, with env0 = envTop − 16, the live set read from σ, and
  ret0 = HW + 5. -/
def layR (σ : Store) : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x1000FFF0
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := HW + 5
  buf := 0x30000000
  bufN := 16
  cb := 0x40000000
  stubRet := 0x400023
  live := VIRBridge.Live σ scaleLay

/-- A region that does not wrap holds exactly the addresses in [b, b + n). (brownfield X86Concrete.lean's, restated: k7 does
not import brownfield.) -/
theorem region_toNat {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

theorem layR_vals (σ : Store) : (layR σ).envLo.toNat = 0x10000000 ∧ (layR σ).envTop.toNat = 0x10010000 ∧
    (layR σ).stkLo.toNat = 0x20000000 ∧ (layR σ).rsp0.toNat = 0x20010000 ∧ (layR σ).buf.toNat = 0x30000000 ∧
    (layR σ).bufN = 16 ∧ (layR σ).cb.toNat = 0x40000000 := by
  simp only [layR] <;> decide

/-- Every byte of a live cell lies below ENV, when σ's one region sits below it. -/
theorem live_lt {σ : Store} {p : Int} {N : Nat} (hR : σ.R = Finmap.singleton p N) (hpl : Placed σ)
    (hwin : p + N ≤ 0x2000000)
    {a : W} (h : S3.inLive (layR σ) a) : a.toNat < 0x10000000 := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  have hm := Finmap.mem_of_lookup_eq_some hq
  rw [hR, Finmap.mem_singleton] at hm
  rw [hm] at hq hc
  rw [hR, Finmap.lookup_singleton_eq] at hq
  have hnN : N = n := Option.some.inj hq
  rw [← hnN] at hi
  obtain ⟨h0, h60⟩ := hpl p N (by rw [hR]; exact Finmap.lookup_singleton_eq)
  have hs := scaleLay_toNat h0 (by omega)
  have h8 := Int.toNat_of_nonneg (show (0 : Int) ≤ 8 * p by omega)
  obtain ⟨j, hj, rfl⟩ := hc
  simp only [cellAddr]
  bv_omega

/-- **layR_ok.** The router's placement is an S3-M layout, for every store whose one region sits below ENV. -/
theorem layR_ok {σ : Store} {p : Int} {N : Nat} (hR : σ.R = Finmap.singleton p N) (hwin : p + N ≤ 0x2000000)
    (hw : σ.WF) (hpl : Placed σ) (hc : CellsInR σ) : (layR σ).Ok where
  env_nowrap := by simp only [layR] <;> decide
  stk_nowrap := by simp only [layR] <;> decide
  stk_lo_le := by simp only [layR] <;> decide
  env0_le_top := by simp only [layR] <;> decide
  envlo_le_env0 := by simp only [layR] <;> decide
  buf_nowrap := by simp only [layR] <;> decide
  cb_nowrap := by simp only [layR] <;> decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layR_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layR_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layR_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    intro a h1 h2
    have := live_lt hR hpl hwin h2
    obtain ⟨e1, -, -, -, -, -, -⟩ := layR_vals σ
    obtain ⟨h1a, -⟩ := h1
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layR_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layR_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    intro a h1 h2
    have := live_lt hR hpl hwin h2
    obtain ⟨-, -, e3, -, -, -, -⟩ := layR_vals σ
    obtain ⟨h1a, -⟩ := h1
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layR_vals σ
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    intro a h1 h2
    have := live_lt hR hpl hwin h2
    obtain ⟨-, -, -, -, e5, e6, -⟩ := layR_vals σ
    have := region_toNat (by omega) h1
    omega
  cb_live := by
    intro a h1 h2
    have := live_lt hR hpl hwin h2
    obtain ⟨-, -, -, -, -, -, e7⟩ := layR_vals σ
    have := region_toNat (by omega) h1
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok hw hpl hc).1

/-- `hlive` for the router's placement: the identity. -/
theorem hlive_r (σ : Store) : ∀ a, VIRBridge.Live σ scaleLay a → (layR σ).live a := fun _ h => h

/-- Cells 0 … n − 1 of a region at base `b`, each holding wm's word, on the empty memory. -/
def cellsMem (wm : WMem) (b : W) : Nat → X86.Mem
  | 0 => X86.Mem.empty
  | n + 1 => (cellsMem wm b n).writeN (cellAddr b (BitVec.ofNat 64 n)) (wm (cellAddr b (BitVec.ofNat 64 n))) 8

/-- Distinct cells of one region are apart, whatever the base (BitVec addition cancels). -/
theorem cell_apart (b : W) {N k l : Nat} (hN : N ≤ 2 ^ 60) (hk : k < N) (hl : l < N) (hkl : k ≠ l) :
    VIRBridge.Apart (cellAddr b (BitVec.ofNat 64 k)) (cellAddr b (BitVec.ofNat 64 l)) := by
  intro i j hi hj e
  simp only [cellAddr] at e
  bv_omega

/-- Cell i reads back wm's word, for i < n ≤ N. -/
theorem cells_read (wm : WMem) (b : W) {N : Nat} (hN : N ≤ 2 ^ 60) : ∀ n i, i < n → n ≤ N →
    (cellsMem wm b n).readN (cellAddr b (BitVec.ofNat 64 i)) 8 = wm (cellAddr b (BitVec.ofNat 64 i))
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hn => by
    show ((cellsMem wm b n).writeN _ _ 8).readN _ 8 = _
    by_cases hin : i = n
    · subst hin; exact VIRBridge.readN_writeN _ _ _
    · rw [VIRBridge.readN_writeN_apart _ _ _ _ (cell_apart b hN (by omega) (by omega) (Ne.symm hin))]
      exact cells_read wm b hN n i (by omega) (by omega)

/-- The witness memory: the N cells, then the driver's five words on top (ret0 at rsp0; envLo and stkLo at CB + 16 and + 24;
  ρ₀ = capWords scaleLay p N at env0 and env0 + 8). -/
def memR (σ : Store) (p : Int) (N : Nat) : X86.Mem :=
  (((((cellsMem (scaleMem σ) (scaleLay p) N).writeN (layR σ).rsp0 (layR σ).ret0 8).writeN ((layR σ).cb + 16)
    (layR σ).envLo 8).writeN ((layR σ).cb + 24) (layR σ).stkLo 8).writeN (layR σ).env0 (scaleLay p) 8).writeN
    ((layR σ).env0 + BitVec.ofNat 64 8) (BitVec.ofNat 64 N) 8

/-- The machine at the loop head H: the driver's registers before its `call` (rsp = rsp0 + 8), on the witness memory. -/
def cpuH (σ : Store) (p : Int) (N : Nat) (H : W) : X86.Cpu :=
  { regs := { r14 := (layR σ).buf, rbx := (layR σ).cb, r12 := (layR σ).env0, rsp := (layR σ).rsp0 + 8 }, rip := H,
    mem := memR σ p N }

open VIRBridge in
/-- **atHead_r.** The loop head's invariant holds at `cpuH`, for every store whose one N-cell region sits below ENV.
  `rep` holds with no bridge from the region's contents: memR writes each cell from `scaleMem σ` itself. -/
theorem atHead_r {σ : Store} {p : Int} {N : Nat} (H : W) (hR : σ.R = Finmap.singleton p N) (hpl : Placed σ)
    (hwin : p + N ≤ 0x2000000) : S3.AtHead (layR σ) H (capWords scaleLay p N) (scaleMem σ) (cpuH σ p N H) where
  stopped := rfl
  rip := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  cb16 := by
    show S3.rd (memR σ p N) ((layR σ).cb + 16) = (layR σ).envLo
    unfold memR S3.rd
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [layR]; intro i j hi hj e; bv_omega)
  cb24 := by
    show S3.rd (memR σ p N) ((layR σ).cb + 24) = (layR σ).stkLo
    unfold memR S3.rd
    rw [readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [layR]; intro i j hi hj e; bv_omega)
  rep := by
    rintro a ⟨q, n, i, hq, hi, rfl⟩
    have hm := Finmap.mem_of_lookup_eq_some hq
    rw [hR, Finmap.mem_singleton] at hm
    rw [hm] at hq ⊢
    rw [hR, Finmap.lookup_singleton_eq] at hq
    have hnN : N = n := Option.some.inj hq
    rw [← hnN] at hi
    have hN : N ≤ 2 ^ 60 := by
      have := hpl p N (by rw [hR]; exact Finmap.lookup_singleton_eq)
      omega
    have hlt : ∀ j, j < 8 → (cellAddr (scaleLay p) (BitVec.ofNat 64 i) + BitVec.ofNat 64 j).toNat < 0x10000000 :=
      fun j hj => live_lt hR hpl hwin ⟨_, ⟨p, N, i, by rw [hR]; exact Finmap.lookup_singleton_eq, hi, rfl⟩, j, hj, rfl⟩
    show (memR σ p N).readN _ 8 = _
    unfold memR
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact cells_read _ _ hN N i hi (le_refl _)
    all_goals (simp only [layR]; intro a b ha hb e; have := hlt b hb; bv_omega)
  words := by
    intro j hj
    rcases j with _ | _ | j
    · show (memR σ p N).readN ((layR σ).env0 + BitVec.ofNat 64 (8 * 0)) 8 = scaleLay p
      simp only [Nat.mul_zero, BitVec.add_zero]
      unfold memR
      rw [readN_writeN_apart]
      · exact readN_writeN _ _ _
      simp only [layR]; intro i j hi hj e; bv_omega
    · show (memR σ p N).readN ((layR σ).env0 + BitVec.ofNat 64 (8 * 1)) 8 = BitVec.ofNat 64 N
      unfold memR
      exact readN_writeN _ _ _
    · simp [capWords] at hj
  hi := by simp only [layR, capWords, List.length_cons, List.length_nil] <;> decide
  stk := by simp only [layR] <;> decide

/-- A word below 2^47 is canonical: bits 63:47 are all zero. (brownfield X86Concrete's, restated.) -/
theorem canonical_of_lt {v : W} (h : v.toNat < 2 ^ 47) : X86.canonical v = true := by
  have h0 : v >>> 47 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl
  simp [X86.canonical, h0]

/-- Every address a placed list defines lies in [pc, pc + its bytes], when that does not wrap. (brownfield X86Concrete's,
restated.) -/
theorem asm_at_le (C : S3.Ctx3) (pc : W) (l : List S3.AI) (hpc : pc.toNat + S3.bytes C l < 2 ^ 64)
    {a : W} {i : X86.Instr} (hm : (a, i) ∈ S3.asm C pc l) : a.toNat ≤ pc.toNat + S3.bytes C l := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < l.length := by rwa [S3.asm_length] at hj
  rw [S3.asm_getElem C pc l j hj'] at he
  have ha : S3.addrAt C pc l j = a := congrArg Prod.fst he
  subst ha
  have hle := S3.bytes_take_le C l j
  simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := pc.isLt
  omega

/-- Every address a placed list defines lies at or above its start, when the list does not wrap (asm_at_le's twin). -/
theorem asm_ge (C : S3.Ctx3) (pc : W) (l : List S3.AI) (hpc : pc.toNat + S3.bytes C l < 2 ^ 64)
    {a : W} {i : X86.Instr} (hm : (a, i) ∈ S3.asm C pc l) : pc.toNat ≤ a.toNat := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < l.length := by rwa [S3.asm_length] at hj
  rw [S3.asm_getElem C pc l j hj'] at he
  have ha : S3.addrAt C pc l j = a := congrArg Prod.fst he
  subst ha
  have hle := S3.bytes_take_le C l j
  simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := pc.isLt
  omega

/-! ## The program: lower3's checked code at baseR, then the driver loop at HW -/

/-- ONE program holding lower3's checked code for (T, M) at baseR AND the driver loop at HW (env0 = layR's). -/
def progW (T : Table) (M : WCode) : X86.Program :=
  { code := (S3.lower3 ilenR T M baseR).code ++
      S3.asm (S3.ctxOf ilenR T M baseR) HW (S3.loopCode baseR 0x1000FFF0 XW HW) }

/-- A program's instructions survive appending more code (DrvWit's hsub1, generic). -/
theorem at_app_left {p : X86.Program} {l : List (W × X86.Instr)} :
    ∀ a i, p.at? a = some i → ({ code := p.code ++ l } : X86.Program).at? a = some i := by
  intro a i h
  simp only [X86.Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, hqi⟩ := h
  simp [X86.Program.at?, List.find?_append, hq, hqi]

/-- The appended code's instructions survive, when no address is shared (DrvWit's hsub2, generic). -/
theorem at_app_right {p : X86.Program} {l : List (W × X86.Instr)} (hd : ∀ q ∈ p.code, ∀ r ∈ l, q.1 ≠ r.1) :
    ∀ a i, ({ code := l } : X86.Program).at? a = some i → ({ code := p.code ++ l } : X86.Program).at? a = some i := by
  intro a i h
  simp only [X86.Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, hri⟩ := h
  have hrm : r ∈ l := List.mem_of_find?_eq_some hr
  have hra : r.1 = a := by simpa using List.find?_some hr
  have hnone : p.code.find? (fun q => q.1 == a) = none := by
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]
    rw [← hra]
    exact hd q hq r hrm
  simp [X86.Program.at?, List.find?_append, hnone, hr, hri]

/-- **prog_facts.** For a lowered term whose checked code at baseR is at most KB bytes: the program CONTAINS lower3's code, holds
    the driver loop at HW, places every instruction at a canonical address, and the code size fits a word. The two placements share
    no address: lower3's end at most baseR + KB = HW − 1, and the loop starts at HW. -/
theorem prog_facts (T : Table) (M : WCode)
    (hB : S3.bytes (S3.ctxOf ilenR T M baseR) (S3.allCode (S3.ctxOf ilenR T M baseR) T M) ≤ KB)
    (hL : S3.bytes (S3.ctxOf ilenR T M baseR) (S3.loopCode baseR 0x1000FFF0 XW HW) ≤ 200) :
    (∀ a i, (S3.lower3 ilenR T M baseR).at? a = some i → (progW T M).at? a = some i) ∧
    S3.CodeAt (S3.ctxOf ilenR T M baseR) (progW T M) HW (S3.loopCode baseR 0x1000FFF0 XW HW) ∧
    (∀ a i, (progW T M).at? a = some i → X86.canonical a = true) ∧
    S3.bytes (S3.ctxOf ilenR T M baseR) (S3.allCode (S3.ctxOf ilenR T M baseR) T M) < 2 ^ 64 := by
  have hb0 : baseR.toNat = 0x400000 := by decide
  have hH0 : 0x400001 ≤ HW.toNat := by decide
  have hH1 : HW.toNat < 2 ^ 40 := by decide
  have hK : KB = HW.toNat - 0x400001 := rfl
  have hpcA : baseR.toNat + S3.bytes (S3.ctxOf ilenR T M baseR) (S3.allCode (S3.ctxOf ilenR T M baseR) T M) < 2 ^ 64 := by
    omega
  have hpcL : HW.toNat + S3.bytes (S3.ctxOf ilenR T M baseR) (S3.loopCode baseR 0x1000FFF0 XW HW) < 2 ^ 64 := by omega
  have hd : ∀ q ∈ (S3.lower3 ilenR T M baseR).code,
      ∀ r ∈ S3.asm (S3.ctxOf ilenR T M baseR) HW (S3.loopCode baseR 0x1000FFF0 XW HW), q.1 ≠ r.1 := by
    intro q hq r hr e
    have h1 := asm_at_le _ _ _ hpcA (a := q.1) (i := q.2) hq
    have h2 := asm_ge _ _ _ hpcL (a := r.1) (i := r.2) hr
    rw [e] at h1
    omega
  refine ⟨at_app_left (p := S3.lower3 ilenR T M baseR)
      (l := S3.asm (S3.ctxOf ilenR T M baseR) HW (S3.loopCode baseR 0x1000FFF0 XW HW)),
    S3.codeAt_sub (at_app_right hd) (S3.codeAt_asm (fun _ => show 1 ≤ 15 by decide) HW _ (by omega)), ?_, by omega⟩
  intro x i h
  have hm : (x, i) ∈ (progW T M).code := X86.at?_mem_at h
  rcases List.mem_append.mp hm with hA | hB'
  · have := asm_at_le _ _ _ hpcA hA
    exact canonical_of_lt (by omega)
  · have := asm_at_le _ _ _ hpcL hB'
    exact canonical_of_lt (by omega)

/-! ## The layout facts every witness shares (any store) -/
theorem retcG (σ : Store) : X86.canonical (layR σ).ret0 = true := by simp only [layR] <;> decide
theorem hNG (σ : Store) : 2 ≤ (layR σ).bufN := by simp only [layR] <;> decide
theorem hEG (σ : Store) : (layR σ).env0.toNat + 8 * 2 ≤ (layR σ).envTop.toNat := by simp only [layR] <;> decide
theorem hCR : ∀ o, 1 ≤ ilenR o := fun _ => (by decide : 1 ≤ 15)
theorem hbaseR : X86.canonical baseR = true := by decide
theorem hXW : X86.canonical XW = true := by decide
theorem hHW : X86.canonical HW = true := by decide

/-! ## The router F: drv_iter_DS, router_driverS and router_served_x86S, from the zero world -/
section router
open VIRL3

abbrev TF : Table := (lower2T [tcap] F []).2
abbrev MF : WCode := (lower2T [tcap] F []).1
abbrev CF : S3.Ctx3 := S3.ctxOf ilenR TF MF baseR
def PF : X86.Program := progW TF MF

set_option maxRecDepth 1000000 in
/-- F's checked code size, decided by the kernel (kswit-probe-001 printed 9,882). The comparison with KB is a separate small
    decision, so a bound that fails is reported without re-evaluating the code. -/
theorem bytesF0 : S3.bytes CF (S3.allCode CF TF MF) = 9882 := by decide +kernel
theorem bytesF : S3.bytes CF (S3.allCode CF TF MF) ≤ KB := by rw [bytesF0]; decide
set_option maxRecDepth 1000000 in
theorem loopF : S3.bytes CF (S3.loopCode baseR 0x1000FFF0 XW HW) ≤ 200 := by decide +kernel

theorem hsubF : ∀ a i, (S3.lower3 ilenR TF MF baseR).at? a = some i → PF.at? a = some i := (prog_facts TF MF bytesF loopF).1
theorem hcodeF : S3.CodeAt CF PF HW (S3.loopCode baseR 0x1000FFF0 XW HW) := (prog_facts TF MF bytesF loopF).2.1
theorem hcanonF : ∀ a i, PF.at? a = some i → X86.canonical a = true := (prog_facts TF MF bytesF loopF).2.2.1
theorem hbF : S3.bytes CF (S3.allCode CF TF MF) < 2 ^ 64 := (prog_facts TF MF bytesF loopF).2.2.2

/-- The zero world: L3's 87-cell region at 0 with no cell written, so every cell holds 0. -/
def σZ : Store := mkWorld []

theorem lookupZ {a v : Int} (h : σZ.H.lookup a = some v) : v = 0 := by
  have hb : Store.nextBase Store.empty = 0 := rfl
  simp only [σZ, mkWorld, List.foldl_nil, Store.alloc, show (0 : Int) < 87 by decide, if_true, hb, Option.map_some,
    Option.getD_some] at h
  rw [Store.lookup_fill] at h
  split_ifs at h
  · exact (Option.some.inj h).symm
  · simp [Store.empty] at h

theorem cellsZ (a : Int) : cells σZ a = 0 := by
  show (σZ.H.lookup a).getD 0 = 0
  cases h : σZ.H.lookup a with
  | none => rfl
  | some v => rw [lookupZ h]; rfl

theorem wZ : W87 σZ := mkWorld_w87 [] (by simp)
theorem wireZ : WireB σZ := fun _ _ _ _ h => by rw [lookupZ h]; omega
/-- The zero world is an RInv world: W87, wire bytes 0, sender 0 and topic 0. -/
theorem rinvZ : RInv σZ := ⟨wZ, wireZ, by simp [SvA, cellsZ], by simp [TvA, cellsZ]⟩

theorem hRZ : σZ.R = Finmap.singleton 0 87 := (w87_regionAt wZ).1
theorem hLZ : (layR σZ).Ok := layR_ok hRZ (by decide) wZ.wf wZ.placed wZ.cellsInR
/-- The machine at the loop head on the zero world's loader image. -/
def sZ : X86.Cpu := cpuH σZ 0 87 HW
theorem hAZ : S3.AtHead (layR σZ) HW (capWords scaleLay 0 87) (scaleMem σZ) sZ := atHead_r HW hRZ wZ.placed (by decide)

set_option maxRecDepth 1000000 in
theorem hNmF : S3.needW MF ≤ (layR σZ).bufN := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hNtF : ∀ x ∈ TF, S3.needW x.2 ≤ (layR σZ).bufN := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hstubF : (layR σZ).stubRet = baseR + BitVec.ofNat 64 (S3.bytes CF (S3.stubHead CF)) := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hEnvF : 8 * S3.envM MF 2 ≤ (layR σZ).env0.toNat - (layR σZ).envLo.toNat := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hStkF : 16 * (S3.frD MF + 2) + 8 ≤ (layR σZ).rsp0.toNat + 8 - (layR σZ).stkLo.toNat := by decide +kernel

/-- One finishing call of F from the zero world (router_iter at k = 1). -/
theorem stepZ : ∃ σ₁, Steps₂ (instL 0 [(Atom.const (.cap 0) : Atom₂)] F, σZ) (.ret (.const (.cap 0)), σ₁) := by
  obtain ⟨σ', hI⟩ := router_iter 1 σZ rinvZ
  cases hI with
  | succ hs _ => exact ⟨_, hs⟩


/-! ## W7: one closed program, four blocks (sizes read by the size probe, then checked here by the kernel) -/
abbrev TD : Table := (lower2T [tcap] dF []).2
abbrev MD : WCode := (lower2T [tcap] dF []).1
def basedW : W := 0x400000
def baseeW : W := 0x480000
def H2W : W := 0x4FFE00
abbrev CD : S3.Ctx3 := S3.ctxOfB true ilenR TD MD basedW
abbrev CE : S3.Ctx3 := S3.ctxOfU ilenR TF MF baseeW
def LT : List S3.AI := .callA basedW :: S3.loopTail (layR σZ).env0 XW H2W
def G1 : List (W × X86.Instr) := S3.asm CD HW LT
def G2 : List (W × X86.Instr) := S3.asm CE H2W [.callA baseeW]
/-- dF's checked code at basedW, F's unchecked code at baseeW, then F's call at H2W and the entry loop at HW. -/
def P7 : X86.Program :=
  { code := (S3.lower3B true ilenR TD MD basedW).code ++ ((S3.lower3u ilenR TF MF baseeW).code ++ (G1 ++ G2)) }

theorem bytesD0 : S3.bytes CD (S3.allCode CD TD MD) = 5205 := by decide +kernel
theorem bytesE0 : S3.bytes CE (S3.allCode CE TF MF) = 9042 := by decide +kernel
theorem bytesLT : S3.bytes CD LT = 136 := by decide +kernel
theorem bytesG2 : S3.bytes CE [.callA baseeW] = 5 := by decide +kernel

theorem boundA {q : W × X86.Instr} (h : q ∈ (S3.lower3B true ilenR TD MD basedW).code) :
    0x400000 ≤ q.1.toNat ∧ q.1.toNat ≤ 0x400000 + 5205 := by
  have h' : q ∈ S3.asm CD basedW (S3.allCode CD TD MD) := h
  have hpc : basedW.toNat + S3.bytes CD (S3.allCode CD TD MD) < 2 ^ 64 := by rw [bytesD0]; decide
  have h1 := asm_ge CD basedW (S3.allCode CD TD MD) hpc (a := q.1) (i := q.2) h'
  have h2 := asm_at_le CD basedW (S3.allCode CD TD MD) hpc (a := q.1) (i := q.2) h'
  rw [bytesD0] at h2
  have hb0 : basedW.toNat = 0x400000 := by decide
  rw [hb0] at h1 h2
  exact ⟨h1, h2⟩
theorem boundB {q : W × X86.Instr} (h : q ∈ (S3.lower3u ilenR TF MF baseeW).code) :
    0x480000 ≤ q.1.toNat ∧ q.1.toNat ≤ 0x480000 + 9042 := by
  have h' : q ∈ S3.asm CE baseeW (S3.allCode CE TF MF) := h
  have hpc : baseeW.toNat + S3.bytes CE (S3.allCode CE TF MF) < 2 ^ 64 := by rw [bytesE0]; decide
  have h1 := asm_ge CE baseeW (S3.allCode CE TF MF) hpc (a := q.1) (i := q.2) h'
  have h2 := asm_at_le CE baseeW (S3.allCode CE TF MF) hpc (a := q.1) (i := q.2) h'
  rw [bytesE0] at h2
  have hb0 : baseeW.toNat = 0x480000 := by decide
  rw [hb0] at h1 h2
  exact ⟨h1, h2⟩
theorem boundG1 {q : W × X86.Instr} (h : q ∈ G1) : HW.toNat ≤ q.1.toNat ∧ q.1.toNat ≤ HW.toNat + 136 := by
  have hpc : HW.toNat + S3.bytes CD LT < 2 ^ 64 := by rw [bytesLT]; decide
  have h1 := asm_ge CD HW LT hpc (a := q.1) (i := q.2) h
  have h2 := asm_at_le CD HW LT hpc (a := q.1) (i := q.2) h
  rw [bytesLT] at h2
  exact ⟨h1, h2⟩
theorem boundG2 {q : W × X86.Instr} (h : q ∈ G2) : H2W.toNat ≤ q.1.toNat ∧ q.1.toNat ≤ H2W.toNat + 5 := by
  have hpc : H2W.toNat + S3.bytes CE [.callA baseeW] < 2 ^ 64 := by rw [bytesG2]; decide
  have h1 := asm_ge CE H2W [.callA baseeW] hpc (a := q.1) (i := q.2) h
  have h2 := asm_at_le CE H2W [.callA baseeW] hpc (a := q.1) (i := q.2) h
  rw [bytesG2] at h2
  exact ⟨h1, h2⟩

theorem hdG : ∀ q ∈ G1, ∀ r ∈ G2, q.1 ≠ r.1 := by
  intro q hq r hr e
  have h1 := boundG1 hq
  have h2 := boundG2 hr
  have hH : HW.toNat = 0x4FFFFB := by decide
  have hH2 : H2W.toNat = 0x4FFE00 := by decide
  rw [e] at h1
  omega
theorem hdB : ∀ q ∈ (S3.lower3u ilenR TF MF baseeW).code, ∀ r ∈ G1 ++ G2, q.1 ≠ r.1 := by
  intro q hq r hr e
  have h1 := boundB hq
  have hH : HW.toNat = 0x4FFFFB := by decide
  have hH2 : H2W.toNat = 0x4FFE00 := by decide
  rcases List.mem_append.mp hr with h | h
  · have h2 := boundG1 h; rw [e] at h1; omega
  · have h2 := boundG2 h; rw [e] at h1; omega
theorem hdA : ∀ q ∈ (S3.lower3B true ilenR TD MD basedW).code,
    ∀ r ∈ (S3.lower3u ilenR TF MF baseeW).code ++ (G1 ++ G2), q.1 ≠ r.1 := by
  intro q hq r hr e
  have h1 := boundA hq
  have hH : HW.toNat = 0x4FFFFB := by decide
  have hH2 : H2W.toNat = 0x4FFE00 := by decide
  rcases List.mem_append.mp hr with h | h
  · have h2 := boundB h; rw [e] at h1; omega
  · rcases List.mem_append.mp h with h' | h'
    · have h2 := boundG1 h'; rw [e] at h1; omega
    · have h2 := boundG2 h'; rw [e] at h1; omega

theorem hsubd : ∀ a i, (S3.lower3B true ilenR TD MD basedW).at? a = some i → P7.at? a = some i :=
  at_app_left (p := S3.lower3B true ilenR TD MD basedW) (l := (S3.lower3u ilenR TF MF baseeW).code ++ (G1 ++ G2))
theorem hsube : ∀ a i, (S3.lower3u ilenR TF MF baseeW).at? a = some i → P7.at? a = some i := fun a i h =>
  at_app_right (p := S3.lower3B true ilenR TD MD basedW) hdA a i
    (at_app_left (p := S3.lower3u ilenR TF MF baseeW) (l := G1 ++ G2) a i h)
theorem hG1sub : ∀ a i, ({ code := G1 } : X86.Program).at? a = some i → P7.at? a = some i := fun a i h =>
  at_app_right (p := S3.lower3B true ilenR TD MD basedW) hdA a i
    (at_app_right (p := S3.lower3u ilenR TF MF baseeW) hdB a i (at_app_left (p := { code := G1 }) (l := G2) a i h))
theorem hG2sub : ∀ a i, ({ code := G2 } : X86.Program).at? a = some i → P7.at? a = some i := fun a i h =>
  at_app_right (p := S3.lower3B true ilenR TD MD basedW) hdA a i
    (at_app_right (p := S3.lower3u ilenR TF MF baseeW) hdB a i (at_app_right (p := { code := G1 }) hdG a i h))

theorem hcodeH : S3.CodeAt CD P7 HW LT :=
  S3.codeAt_sub hG1sub (S3.codeAt_asm (fun _ => show 1 ≤ 15 by decide) HW LT (by rw [bytesLT]; decide))
theorem hcodeH₂ : S3.CodeAt CE P7 H2W [.callA baseeW] :=
  S3.codeAt_sub hG2sub (S3.codeAt_asm (fun _ => show 1 ≤ 15 by decide) H2W _ (by rw [bytesG2]; decide))

theorem hcanon7 : ∀ a i, P7.at? a = some i → X86.canonical a = true := by
  intro x i h
  have hm : (x, i) ∈ P7.code := X86.at?_mem_at h
  have hH : HW.toNat = 0x4FFFFB := by decide
  rcases List.mem_append.mp hm with hA | hR
  · have hb : x.toNat ≤ 0x400000 + 5205 := (boundA hA).2
    exact canonical_of_lt (by omega)
  · rcases List.mem_append.mp hR with hB | hR2
    · have hb : x.toNat ≤ 0x480000 + 9042 := (boundB hB).2
      exact canonical_of_lt (by omega)
    · rcases List.mem_append.mp hR2 with h1 | h2
      · have hb : x.toNat ≤ HW.toNat + 136 := (boundG1 h1).2
        exact canonical_of_lt (by omega)
      · have hH2 : H2W.toNat = 0x4FFE00 := by decide
        have hb : x.toNat ≤ H2W.toNat + 5 := (boundG2 h2).2
        exact canonical_of_lt (by omega)

theorem hNmD : S3.needW MD ≤ (layR σZ).bufN := by decide +kernel
theorem hNtD : ∀ x ∈ TD, S3.needW x.2 ≤ (layR σZ).bufN := by decide +kernel

/-- **wW7.** `K7.router_entry`, every premise discharged, at the closed program P7 from the zero world's loader image at the
    loop head HW. -/
def wW7 := router_entry (σ := σZ) (p₀ := 0) (w87_regionAt wZ) wZ.wf wZ.placed wZ.cellsInR (m := scaleMem σZ) rfl
  (ilen := ilenR) (based := basedW) (basee := baseeW) (H := HW) (H₂ := H2W) (XF := XW) (Cd := CD) (Ce := CE) (P := P7)
  (L := layR σZ) rfl hsubd rfl hsube hCR (by rw [bytesD0]; decide) (by rw [bytesE0]; decide) hNmD hNtD hNmF hNtF hLZ hcanon7
  (by decide) (by decide) hcodeH hcodeH₂ (by decide) (by decide) hXW (by decide) (hNG σZ) (hEG σZ)
  (by simp only [layR] <;> decide) (hlive_r σZ) hAZ

/-- **wW7T.** `K7.router_entry_tied`, every premise discharged, at the closed program P7 from the zero world's loader image at the
    loop head HW. -/
def wW7T := router_entry_tied (σ := σZ) (p₀ := 0) (w87_regionAt wZ) wZ.wf wZ.placed wZ.cellsInR (m := scaleMem σZ) rfl
  (ilen := ilenR) (based := basedW) (basee := baseeW) (H := HW) (H₂ := H2W) (XF := XW) (Cd := CD) (Ce := CE) (P := P7)
  (L := layR σZ) rfl hsubd rfl hsube hCR (by rw [bytesD0]; decide) (by rw [bytesE0]; decide) hNmD hNtD hNmF hNtF hLZ hcanon7
  (by decide) (by decide) hcodeH hcodeH₂ (by decide) (by decide) hXW (by decide) (hNG σZ) (hEG σZ)
  (by simp only [layR] <;> decide) (hlive_r σZ) hAZ

end router
end KW
end K7
#print axioms K7.KW.wW7
#print axioms K7.KW.wW7T
#print axioms K7.KW.hcanon7
