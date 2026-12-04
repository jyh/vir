/-
  RED CONTROL (k7/attempts/KSWitRed.lean): KSWit.lean with HW := 0x420000, inside stepT's code. PREDICTED: EXIT=1 with exactly ONE error, at bytesT's decide; wX, wXN (and bytesT's dependents) on sorryAx; wDS, wRD, wRS standard.
  containment form (K7/DriverKS.lean): drv_iter_DS, router_driverS, router_served_x86S, deflate_x86S and deflate_x86_NS. Every
  premise is discharged at ONE concrete program per term: lower3's CHECKED code at 0x400000 AND the driver loop at H, in the same
  Program, the pair no program met in the old equality forms. The router's three start from the zero world (an RInv world,
  87 cells); DEFLATE's two from the loader image of `initStore #[] 0 false 0` (3,626 cells), at k = 0 for deflate_x86S.
  The placement (layR, the cells memory, the AtHead state) is RouterConcrete's R1-R2 (k7/K7/RouterConcrete.lean at 396af91,
  STATUS-vir row 528), PORTED by a counted replacement: the region length 87 becomes a parameter N, ret0 becomes HW + 5, and the
  DriverCall state becomes an AtHead state. Sizes from the probes kswit-probe-001 and -002 (F 9,882 B, stepT 193,531 B).
  PREDICTION, written before any build: saltbuild EXIT=0, 0 errors in both orders; wDS, wRD, wRS, wX and wXN depend on at most
  [propext, Classical.choice, Quot.sound]. The red control (k7/attempts/KSWitRed.lean) is this file with HW inside stepT's code.
-/
import K7.DriverKS

namespace K7
namespace KW
open VIRL1 VIRL2 VIRC K5

/-- The loop head H = 0x500000 − 5, so ret0 = H + 5 is RouterConcrete's 0x500000. lower3's code at 0x400000 must end below it
    (bytes ≤ KB), and the loop occupies [H, H + 136). -/
def HW : W := 0x420000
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

/-- **wDS.** `K7.drv_iter_DS` with EVERY premise discharged, at F's checked code plus the loop, from the zero world's loader
    image at the loop head: the machine reaches the loop head again, related to the store after one call. -/
theorem wDS : ∃ σ₁ n ρw' m', S3.AtHead (layR σZ) HW ρw' m' (X86.runP PF n sZ) ∧
    EnvRel TF scaleLay σ₁ [tcap] ([(Atom.const (.cap 0) : Atom₂)].map valOf) ρw' ∧
    Layout σ₁ scaleLay ∧ MemRel scaleLay σ₁ m' ∧ σ₁.R = σZ.R := by
  obtain ⟨σ₁, hs⟩ := stepZ
  obtain ⟨hl, hm⟩ := loader_ok wZ.wf wZ.placed wZ.cellsInR
  exact ⟨σ₁, drv_iter_DS F F_typed F_wfB F_fnOk F_ok2 F_table hs (router_inR wZ wireZ) (lay := scaleLay)
    (envRel_cap1 wZ.R0) hl hm (ilen := ilenR) (base := baseR) (C := CF) (P := PF) (L := layR σZ) (H := HW) (X := XW)
    rfl hsubF hCR hbF hNmF hNtF hLZ hcanonF (retcG σZ) hstubF hcodeF hbaseR hXW hHW rfl (hNG σZ) (hEG σZ) (hlive_r σZ) hAZ
    F_tbl_nil hEnvF hStkF⟩

/-- **wRD.** `K7.router_driverS` with EVERY premise discharged, its iteration included, for every k from the zero world. -/
theorem wRD (k : Nat) : ∃ σ' n ρw' m', IterRel F 0 k σZ σ' ∧ S3.AtHead (layR σZ) HW ρw' m' (X86.runP PF n sZ) ∧
    Layout σ' scaleLay ∧ MemRel scaleLay σ' m' := by
  obtain ⟨σ', hI⟩ := router_iter k σZ rinvZ
  obtain ⟨hl, hm⟩ := loader_ok wZ.wf wZ.placed wZ.cellsInR
  obtain ⟨n, ρw', m', h1, h2, h3⟩ := router_driverS (ilen := ilenR) (base := baseR) (C := CF) (P := PF) (L := layR σZ)
    (H := HW) (X := XW) rfl hsubF hCR hbF hNmF hNtF hLZ hcanonF (retcG σZ) hstubF hcodeF hbaseR hXW hHW rfl (hNG σZ)
    (hEG σZ) hEnvF hStkF hI rinvZ (hlive_r σZ) (envRel_cap1 wZ.R0) hl hm hAZ
  exact ⟨σ', n, ρw', m', hI, h1, h2, h3⟩

/-- **wRS.** `K7.router_served_x86S` with EVERY premise discharged, for every k from the zero world. -/
theorem wRS (k : Nat) : ∃ σk n ρw' m', IterRel F 0 k σZ σk ∧ S3.AtHead (layR σZ) HW ρw' m' (X86.runP PF n sZ) ∧
    MemRel scaleLay σk m' :=
  router_served_x86S rinvZ (ilen := ilenR) (base := baseR) (C := CF) (P := PF) (L := layR σZ) (H := HW) (X := XW) rfl
    hsubF hCR hbF hNmF hNtF hLZ hcanonF (retcG σZ) hstubF hcodeF hbaseR hXW hHW rfl (hNG σZ) (hEG σZ) hEnvF hStkF
    (hlive_r σZ) hAZ k

end router

/-! ## DEFLATE's stepT: deflate_x86S and deflate_x86_NS, from the loader image of initStore #[] 0 false 0 -/
section deflate
open VIRDeflate VIRDeflate.Step

abbrev TT : Table := (lower2T [tcap] stepT []).2
abbrev MT : WCode := (lower2T [tcap] stepT []).1
abbrev CT : S3.Ctx3 := S3.ctxOf ilenR TT MT baseR
def PT : X86.Program := progW TT MT

set_option maxRecDepth 1000000 in
/-- stepT's checked code size, decided by the kernel (kswit-probe-001 printed 193,531). kswit-001 aborted on a stack overflow
    (EXIT=134) while the one-step bound `bytes ≤ KB` was FALSE here; the likeliest cause, not yet isolated, is the false decision
    over 14,173 instructions being re-evaluated for its message. So the bound is a separate small decision. -/
theorem bytesT0 : S3.bytes CT (S3.allCode CT TT MT) = 193531 := by decide +kernel
theorem bytesT : S3.bytes CT (S3.allCode CT TT MT) ≤ KB := by rw [bytesT0]; decide
set_option maxRecDepth 1000000 in
theorem loopT : S3.bytes CT (S3.loopCode baseR 0x1000FFF0 XW HW) ≤ 200 := by decide +kernel

theorem hsubT : ∀ a i, (S3.lower3 ilenR TT MT baseR).at? a = some i → PT.at? a = some i := (prog_facts TT MT bytesT loopT).1
theorem hcodeT : S3.CodeAt CT PT HW (S3.loopCode baseR 0x1000FFF0 XW HW) := (prog_facts TT MT bytesT loopT).2.1
theorem hcanonT : ∀ a i, PT.at? a = some i → X86.canonical a = true := (prog_facts TT MT bytesT loopT).2.2.1
theorem hbT : S3.bytes CT (S3.allCode CT TT MT) < 2 ^ 64 := (prog_facts TT MT bytesT loopT).2.2.2

/-- DEFLATE's start store for the empty input: one region of L0 0 0 = 3,626 cells at 0. -/
def σD : Store := initStore #[] 0 false 0
abbrev ND : Nat := L0 (#[] : Array Nat).size 0

theorem hbyteD : ∀ x ∈ (#[] : Array Nat), x < 256 := by simp
theorem hn32D : (#[] : Array Nat).size < 2 ^ 32 := by decide
theorem hom32D : (0 : Nat) < 2 ^ 32 := by decide
theorem hp1D : (0 : Int) + (ND : Int) ≤ 2 ^ 60 := by decide
theorem shapeD : Shape (Finmap.singleton 0 ND) σD := initStore_shape hbyteD hn32D hom32D 0
theorem placedD : Placed σD := by
  intro q n hq
  rw [shapeD.reg] at hq
  obtain ⟨rfl, rfl⟩ := lookup_single hq
  exact ⟨le_refl _, hp1D⟩
theorem hLD : (layR σD).Ok := layR_ok shapeD.reg (by decide) shapeD.wf placedD shapeD.cells
/-- The machine at the loop head on DEFLATE's loader image. -/
def sD : X86.Cpu := cpuH σD 0 ND HW
theorem hAD : S3.AtHead (layR σD) HW (capWords scaleLay 0 ND) (scaleMem σD) sD := atHead_r HW shapeD.reg placedD (by decide)

set_option maxRecDepth 1000000 in
theorem hNmT : S3.needW MT ≤ (layR σD).bufN := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hNtT : ∀ x ∈ TT, S3.needW x.2 ≤ (layR σD).bufN := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hstubT : (layR σD).stubRet = baseR + BitVec.ofNat 64 (S3.bytes CT (S3.stubHead CT)) := by decide +kernel

/-- **wX.** `K7.deflate_x86S` with EVERY premise discharged, at stepT's checked code plus the loop, at k = 0. -/
def wX := deflate_x86S (b := #[]) (om := 0) (lit := false) (p := 0) hbyteD hn32D hom32D (le_refl _) hp1D stepT_table
  (ilen := ilenR) (base := baseR) (C := CT) (P := PT) (L := layR σD) (H := HW) (X := XW) rfl hsubT hCR hbT hNmT hNtT hLD
  hcanonT (retcG σD) hstubT hcodeT hbaseR hXW hHW rfl (hNG σD) (hEG σD) (hlive_r σD) hAD (k := 0) rfl

/-- **wXN.** `K7.deflate_x86_NS` with EVERY premise discharged, at stepT's checked code plus the loop (its conclusion is for
    every k). -/
def wXN := deflate_x86_NS (b := #[]) (om := 0) (lit := false) (p := 0) hbyteD hn32D hom32D (le_refl _) hp1D
  (ilen := ilenR) (base := baseR) (C := CT) (P := PT) (L := layR σD) (H := HW) (X := XW) rfl hsubT hCR hbT hNmT hNtT hLD
  hcanonT (retcG σD) hstubT hcodeT hbaseR hXW hHW rfl (hNG σD) (hEG σD) (hlive_r σD) hAD

end deflate

end KW
end K7

#print axioms K7.KW.layR_ok
#print axioms K7.KW.atHead_r
#print axioms K7.KW.prog_facts
#print axioms K7.KW.bytesF
#print axioms K7.KW.bytesT
#print axioms K7.KW.rinvZ
#print axioms K7.KW.wDS
#print axioms K7.KW.wRD
#print axioms K7.KW.wRS
#print axioms K7.KW.wX
#print axioms K7.KW.wXN
#check @K7.KW.wX
#check @K7.KW.wXN
