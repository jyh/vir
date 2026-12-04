/- Row 697 (O95, k7): the router's five exits RUN on the machine, at both rigs: each input's machine, run its step count,
   is Returned DONE with its CODE word: the kernel decides the run's five fields, and the conclusion follows from them by
   small steps. It lifts ADDENDUM 9's limit (the step count chosen, never
   displayed, no machine run computed). The step counts were measured first by a scratch evaluation and are read into this
   file by script: trunc 70, bad magic 601, ACL 601, no tokens 601, emit 661, the same at both rigs.
   probes/RouterWit5.lean is copied whole by script at a73019f, the namespace renamed, so each computed run sits beside the
   reading it makes concrete (xTruncZ … xEmitQ: each run is a concrete witness of the ∃ mm that reading proves).
   LIMIT: the five inputs of A.4 at two rigs; the counts are this program's, at these layouts. -/
import K7.RouterProved
import K7.RouterAll
import K7.RouterR4
import K7.RouterTriple86
import K7.RouterDriver
import K7.DeflateDriver

namespace K7
namespace RW697
open VIRL1 VIRL2 VIRC K5
set_option maxRecDepth 200000
open VIRL1 VIRL2 VIRC K5

/-- The router's placement: layU's, with env0 = envTop − 16 and the live set read from σ. -/
def layR (σ : Store) : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x1000FFF0
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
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
theorem live_lt {σ : Store} {p : Int} (hR : σ.R = Finmap.singleton p 87) (hpl : Placed σ) (hwin : p + 87 ≤ 0x2000000)
    {a : W} (h : S3.inLive (layR σ) a) : a.toNat < 0x10000000 := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  have hm := Finmap.mem_of_lookup_eq_some hq
  rw [hR, Finmap.mem_singleton] at hm
  rw [hm] at hq hc
  rw [hR, Finmap.lookup_singleton_eq] at hq
  obtain rfl := Option.some.inj hq
  obtain ⟨h0, h60⟩ := hpl p 87 (by rw [hR]; exact Finmap.lookup_singleton_eq)
  have hs := scaleLay_toNat h0 (by omega)
  have h8 := Int.toNat_of_nonneg (show (0 : Int) ≤ 8 * p by omega)
  obtain ⟨j, hj, rfl⟩ := hc
  simp only [cellAddr]
  bv_omega

/-- **layR_ok.** The router's placement is an S3-M layout, for every store whose one region sits below ENV. -/
theorem layR_ok {σ : Store} {p : Int} {f : Int → Int} (hreg : RegionAt p 87 f σ) (hwin : p + 87 ≤ 0x2000000)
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
    have := live_lt hreg.1 hpl hwin h2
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
    have := live_lt hreg.1 hpl hwin h2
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
    have := live_lt hreg.1 hpl hwin h2
    obtain ⟨-, -, -, -, e5, e6, -⟩ := layR_vals σ
    have := region_toNat (by omega) h1
    omega
  cb_live := by
    intro a h1 h2
    have := live_lt hreg.1 hpl hwin h2
    obtain ⟨-, -, -, -, -, -, e7⟩ := layR_vals σ
    have := region_toNat (by omega) h1
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok hw hpl hc).1

/-- `hlive` for the router's placement: the identity. -/
theorem hlive_r (σ : Store) : ∀ a, VIRBridge.Live σ scaleLay a → (layR σ).live a := fun _ h => h

/-! ## Part R2: the witness machine (PREDICTIONS-ROUTER-R2; the probe attempts/RouterR2Probe.lean came first, k7-043)
The 87 cells are written by a recursion on n, so no read unrolls 87 writes; the driver's five words go concretely on top. -/

/-- Cells 0 … n − 1 of a region at base `b`, each holding wm's word, on the empty memory. -/
def cellsMem (wm : WMem) (b : W) : Nat → X86.Mem
  | 0 => X86.Mem.empty
  | n + 1 => (cellsMem wm b n).writeN (cellAddr b (BitVec.ofNat 64 n)) (wm (cellAddr b (BitVec.ofNat 64 n))) 8

/-- Distinct cells of one region are apart, whatever the base (BitVec addition cancels). -/
theorem cell_apart (b : W) {k l : Nat} (hk : k < 87) (hl : l < 87) (hkl : k ≠ l) :
    VIRBridge.Apart (cellAddr b (BitVec.ofNat 64 k)) (cellAddr b (BitVec.ofNat 64 l)) := by
  intro i j hi hj e
  simp only [cellAddr] at e
  bv_omega

/-- Cell i reads back wm's word, for i < n ≤ 87. -/
theorem cells_read (wm : WMem) (b : W) : ∀ n i, i < n → n ≤ 87 →
    (cellsMem wm b n).readN (cellAddr b (BitVec.ofNat 64 i)) 8 = wm (cellAddr b (BitVec.ofNat 64 i))
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hn => by
    show ((cellsMem wm b n).writeN _ _ 8).readN _ 8 = _
    by_cases hin : i = n
    · subst hin; exact VIRBridge.readN_writeN _ _ _
    · rw [VIRBridge.readN_writeN_apart _ _ _ _ (cell_apart b (by omega) (by omega) (Ne.symm hin))]
      exact cells_read wm b n i (by omega) (by omega)

/-- The witness memory: the 87 cells, then the driver's five words on top (ret0 at rsp0; envLo and stkLo at CB + 16 and + 24;
  ρ₀ = capWords scaleLay p 87 at env0 and env0 + 8). -/
def memR (σ : Store) (p : Int) : X86.Mem :=
  (((((cellsMem (scaleMem σ) (scaleLay p) 87).writeN (layR σ).rsp0 (layR σ).ret0 8).writeN ((layR σ).cb + 16)
    (layR σ).envLo 8).writeN ((layR σ).cb + 24) (layR σ).stkLo 8).writeN (layR σ).env0 (scaleLay p) 8).writeN
    ((layR σ).env0 + BitVec.ofNat 64 8) (BitVec.ofNat 64 87) 8

/-- The machine at the driver's call into the code base `b`. -/
def cpuR (σ : Store) (p : Int) (b : W) : X86.Cpu :=
  { regs := { r14 := (layR σ).buf, rbx := (layR σ).cb, r12 := (layR σ).env0, rsp := (layR σ).rsp0 }, rip := b,
    mem := memR σ p }

open VIRBridge in
/-- **driverCall_r.** The driver's calling contract holds at `cpuR`, for every store whose one 87-cell region sits below ENV.
  `rep` holds with no bridge from the region's contents: memR writes each cell from `scaleMem σ` itself. -/
theorem driverCall_r {σ : Store} {p : Int} (b : W) (hR : σ.R = Finmap.singleton p 87) (hpl : Placed σ)
    (hwin : p + 87 ≤ 0x2000000) : S3.DriverCall (layR σ) (capWords scaleLay p 87) (scaleMem σ) (cpuR σ p b) where
  stopped := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by
    show S3.rd (memR σ p) (layR σ).rsp0 = (layR σ).ret0
    unfold memR S3.rd
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [layR]; intro i j hi hj e; bv_omega)
  cb16 := by
    show S3.rd (memR σ p) ((layR σ).cb + 16) = (layR σ).envLo
    unfold memR S3.rd
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [layR]; intro i j hi hj e; bv_omega)
  cb24 := by
    show S3.rd (memR σ p) ((layR σ).cb + 24) = (layR σ).stkLo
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
    obtain rfl := Option.some.inj hq
    have hlt : ∀ j, j < 8 → (cellAddr (scaleLay p) (BitVec.ofNat 64 i) + BitVec.ofNat 64 j).toNat < 0x10000000 :=
      fun j hj => live_lt hR hpl hwin ⟨_, ⟨p, 87, i, by rw [hR]; exact Finmap.lookup_singleton_eq, hi, rfl⟩, j, hj, rfl⟩
    show (memR σ p).readN _ 8 = _
    unfold memR
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact cells_read _ _ 87 i hi (le_refl _)
    all_goals (simp only [layR]; intro a b ha hb e; have := hlt b hb; bv_omega)
  words := by
    intro j hj
    rcases j with _ | _ | j
    · show (memR σ p).readN ((layR σ).env0 + BitVec.ofNat 64 (8 * 0)) 8 = scaleLay p
      simp only [Nat.mul_zero, BitVec.add_zero]
      unfold memR
      rw [readN_writeN_apart]
      · exact readN_writeN _ _ _
      simp only [layR]; intro i j hi hj e; bv_omega
    · show (memR σ p).readN ((layR σ).env0 + BitVec.ofNat 64 (8 * 1)) 8 = BitVec.ofNat 64 87
      unfold memR
      exact readN_writeN _ _ _
    · simp [capWords] at hj
  hi := by simp only [layR, capWords, List.length_cons, List.length_nil] <;> decide
  stk := by simp only [layR] <;> decide

/-! ## Part R3: the closed code facts and the router at the witness (PREDICTIONS-ROUTER-R3; the probe attempts/RouterR3Probe.lean
came first, k7-046: 9,042 bytes, 651 instructions, stub 35). -/

open VIRL3

/-- brownfield X86Concrete's ilen15 and base0, restated: k7 does not import brownfield. -/
def ilenR : X86.Op → Nat := fun _ => 15
def baseR : W := 0x400000
def CR : S3.Ctx3 := S3.ctxOfU ilenR (lower2T [tcap] F []).2 (lower2T [tcap] F []).1 baseR
def PR : X86.Program := S3.lower3u ilenR (lower2T [tcap] F []).2 (lower2T [tcap] F []).1 baseR

-- The router's code size, a closed fact (land11's options).
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesR : S3.bytes CR (S3.allCode CR (lower2T [tcap] F []).2 (lower2T [tcap] F []).1) = 9042 := by
  decide

theorem stubR (σ : Store) : (layR σ).stubRet = baseR + BitVec.ofNat 64 (S3.bytes CR (S3.stubHead CR)) := by
  simp only [layR] <;> decide

theorem retcR (σ : Store) : X86.canonical (layR σ).ret0 = true := by
  simp only [layR] <;> decide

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

/-- Every code address of the router's program is canonical (land11's hcanon11 form). -/
theorem hcanonR : ∀ x i, PR.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CR baseR (S3.allCode CR (lower2T [tcap] F []).2 (lower2T [tcap] F []).1) :=
    X86.at?_mem_at h
  have hb0 : baseR.toNat = 0x400000 := by decide
  have hb := bytesR
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- **router_x86_run.** The L3 router on the concrete layout `layR σ`, from the witness machine `cpuR σ p baseR`: for every store
whose one 87-cell region sits below ENV and every finishing source run, the final store is R4's post-state, AND the machine ends
DONE with the result related to it, or at OVF, or at a declared RES exit. Only source-side premises and the window remain. -/
theorem router_x86_run {σ : Store} {p : Int} {f : Int → Int} (hreg : RegionAt p 87 f σ)
    (hs0 : 0 ≤ SvA f p) (hs4 : SvA f p < 4) (ht0 : 0 ≤ TvA f p) (ht4 : TvA f p < 4)
    (hw : σ.WF) (hpl : Placed σ) (hc : CellsInR σ) (hwin : p + 87 ≤ 0x2000000)
    {a : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (instL 0 [(Atom.const (.cap p) : Atom₂)] F, σ) (.ret a, σ')) (hev : Atom.eval a = some w) :
    RegionAt p 87 (postF f p) σ' ∧ ∃ mm,
      (∃ W', S3.R3 CR PR (layR σ) W' (X86.runP PR mm (cpuR σ p baseR)) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [tcap] F []).2 scaleLay σ' tcap (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [tcap] F []).2 j (.run (lower2T [tcap] F []).1 (capWords scaleLay p 87) [], scaleMem σ) Wr ∧
        S3.ResWhy (layR σ) Wr.1 ∧ S3.ResExit (layR σ) (X86.runP PR mm (cpuR σ p baseR))) :=
  router_triple_x86_proved_p hreg hs0 hs4 ht0 ht4 hw hpl hc (ilen := ilenR) (base := baseR) (C := CR) (P := PR)
    (L := layR σ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by rw [bytesR]; decide) (by simp only [layR] <;> decide)
    (layR_ok hreg hwin hw hpl hc) hcanonR (retcR σ) (stubR σ) (driverCall_r baseR hreg.1 hpl hwin) rfl (hlive_r σ) hs hev


/-! ## The zero world (KSWit.lean's, verbatim) -/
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

/-- Every lookup in σZ reads 0 through `getD` (from lookupZ). -/
theorem lz (a : Int) : (σZ.H.lookup a).getD 0 = 0 := by
  cases h : σZ.H.lookup a with
  | none => rfl
  | some v => exact lookupZ h

/-! ## The checked context (S3.lower3 at ilenR, baseR) -/
abbrev TF : Table := (lower2T [tcap] F []).2
abbrev MF : WCode := (lower2T [tcap] F []).1
abbrev CF : S3.Ctx3 := S3.ctxOf ilenR TF MF baseR
def PL : X86.Program := S3.lower3 ilenR TF MF baseR

theorem bytesF0 : S3.bytes CF (S3.allCode CF TF MF) = 9882 := by decide +kernel

theorem hcanonL : ∀ x i, PL.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CF baseR (S3.allCode CF TF MF) := X86.at?_mem_at h
  have hb0 : baseR.toNat = 0x400000 := by decide
  have hb := bytesF0
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem stubF : (layR σZ).stubRet = baseR + BitVec.ofNat 64 (S3.bytes CF (S3.stubHead CF)) := by decide +kernel
theorem hEnvF : 8 * S3.envM MF 2 ≤ (layR σZ).env0.toNat - (layR σZ).envLo.toNat := by decide +kernel
theorem hStkF : 16 * (S3.frD MF + 2) + 8 ≤ (layR σZ).rsp0.toNat + 8 - (layR σZ).stkLo.toNat := by decide +kernel
theorem hLZ : (layR σZ).Ok := layR_ok (w87_regionAt wZ) (by decide) wZ.wf wZ.placed wZ.cellsInR
theorem hDZ : S3.DriverCall (layR σZ) (capWords scaleLay 0 87) (scaleMem σZ) (cpuR σZ 0 baseR) :=
  driverCall_r baseR hRZ wZ.placed (by decide)

/-- The checked rig at the zero world. -/
theorem RZ : Rig ilenR baseR CF PL (layR σZ) :=
  ⟨rfl, rfl, fun _ => (by decide : 1 ≤ 15), by rw [bytesF0]; decide, by simp only [layR] <;> decide, hLZ, hcanonL,
    retcR σZ, stubF, hEnvF, hStkF⟩

/-- `hlive` for EVERY W87 world: each such world's region map is σZ's (w87_regionAt), so its live cells are σZ's. -/
theorem hliveAll : ∀ σ, W87 σ → ∀ a, VIRBridge.Live σ scaleLay a → (layR σZ).live a := by
  intro σ hW a ⟨p, n, i, hp, hi, ha⟩
  show VIRBridge.Live σZ scaleLay a
  refine ⟨p, n, i, ?_, hi, ha⟩
  rw [(w87_regionAt wZ).1, ← (w87_regionAt hW).1]
  exact hp

/-- **five_exits, closed:** at the checked rig RZ, every premise proved. -/
def wFive := five_exits RZ hliveAll

/-! ## The SECOND rig RQ (row 695): another ilen, another base, another layout -/

/-- The second placement: ENV, STACK, BUF and CB end to end (ENV [envLo, envTop), the stack [stkLo, rsp0 + 8), BUF 5 words,
    CB 32 bytes); ENV is exactly 8 · envM (35 words) below env0, the stack exactly 16 · (frD + 2) + 8 bytes (frD = 1); ret0 is
    the highest canonical lower-half address; the live set read from σ, as layR's. -/
def layQ (σ : Store) : S3.Lay3 where
  envLo := 0x600000000000
  envTop := 0x600000000128
  env0 := 0x600000000118
  stkLo := 0x600000000128
  rsp0 := 0x600000000158
  ret0 := 0x7FFFFFFFFFFF
  buf := 0x600000000160
  bufN := 5
  cb := 0x600000000188
  stubRet := 0x7FFFFFFFE00D
  live := VIRBridge.Live σ scaleLay

theorem layQ_vals (σ : Store) : (layQ σ).envLo.toNat = 0x600000000000 ∧ (layQ σ).envTop.toNat = 0x600000000128 ∧
    (layQ σ).stkLo.toNat = 0x600000000128 ∧ (layQ σ).rsp0.toNat = 0x600000000158 ∧ (layQ σ).buf.toNat = 0x600000000160 ∧
    (layQ σ).bufN = 5 ∧ (layQ σ).cb.toNat = 0x600000000188 := by
  simp only [layQ] <;> decide

/-- Every byte of a live cell lies below ENV, when σ's one region sits below it. -/
theorem live_ltQ {σ : Store} {p : Int} (hR : σ.R = Finmap.singleton p 87) (hpl : Placed σ) (hwin : p + 87 ≤ 0x2000000)
    {a : W} (h : S3.inLive (layQ σ) a) : a.toNat < 0x10000000 := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  have hm := Finmap.mem_of_lookup_eq_some hq
  rw [hR, Finmap.mem_singleton] at hm
  rw [hm] at hq hc
  rw [hR, Finmap.lookup_singleton_eq] at hq
  obtain rfl := Option.some.inj hq
  obtain ⟨h0, h60⟩ := hpl p 87 (by rw [hR]; exact Finmap.lookup_singleton_eq)
  have hs := scaleLay_toNat h0 (by omega)
  have h8 := Int.toNat_of_nonneg (show (0 : Int) ≤ 8 * p by omega)
  obtain ⟨j, hj, rfl⟩ := hc
  simp only [cellAddr]
  bv_omega

/-- **layQ_ok.** The router's placement is an S3-M layout, for every store whose one region sits below ENV. -/
theorem layQ_ok {σ : Store} {p : Int} {f : Int → Int} (hreg : RegionAt p 87 f σ) (hwin : p + 87 ≤ 0x2000000)
    (hw : σ.WF) (hpl : Placed σ) (hc : CellsInR σ) : (layQ σ).Ok where
  env_nowrap := by simp only [layQ] <;> decide
  stk_nowrap := by simp only [layQ] <;> decide
  stk_lo_le := by simp only [layQ] <;> decide
  env0_le_top := by simp only [layQ] <;> decide
  envlo_le_env0 := by simp only [layQ] <;> decide
  buf_nowrap := by simp only [layQ] <;> decide
  cb_nowrap := by simp only [layQ] <;> decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layQ_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layQ_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layQ_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    intro a h1 h2
    have := live_ltQ hreg.1 hpl hwin h2
    obtain ⟨e1, -, -, -, -, -, -⟩ := layQ_vals σ
    obtain ⟨h1a, -⟩ := h1
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layQ_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layQ_vals σ
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    intro a h1 h2
    have := live_ltQ hreg.1 hpl hwin h2
    obtain ⟨-, -, e3, -, -, -, -⟩ := layQ_vals σ
    obtain ⟨h1a, -⟩ := h1
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layQ_vals σ
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    intro a h1 h2
    have := live_ltQ hreg.1 hpl hwin h2
    obtain ⟨-, -, -, -, e5, e6, -⟩ := layQ_vals σ
    have := region_toNat (by omega) h1
    omega
  cb_live := by
    intro a h1 h2
    have := live_ltQ hreg.1 hpl hwin h2
    obtain ⟨-, -, -, -, -, -, e7⟩ := layQ_vals σ
    have := region_toNat (by omega) h1
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok hw hpl hc).1

/-- `hlive` for the router's placement: the identity. -/
theorem hlive_q (σ : Store) : ∀ a, VIRBridge.Live σ scaleLay a → (layQ σ).live a := fun _ h => h

/-- The witness memory: the 87 cells, then the driver's five words on top (ret0 at rsp0; envLo and stkLo at CB + 16 and + 24;
  ρ₀ = capWords scaleLay p 87 at env0 and env0 + 8). -/
def memQ (σ : Store) (p : Int) : X86.Mem :=
  (((((cellsMem (scaleMem σ) (scaleLay p) 87).writeN (layQ σ).rsp0 (layQ σ).ret0 8).writeN ((layQ σ).cb + 16)
    (layQ σ).envLo 8).writeN ((layQ σ).cb + 24) (layQ σ).stkLo 8).writeN (layQ σ).env0 (scaleLay p) 8).writeN
    ((layQ σ).env0 + BitVec.ofNat 64 8) (BitVec.ofNat 64 87) 8

/-- The machine at the driver's call into the code base `b`. -/
def cpuQ (σ : Store) (p : Int) (b : W) : X86.Cpu :=
  { regs := { r14 := (layQ σ).buf, rbx := (layQ σ).cb, r12 := (layQ σ).env0, rsp := (layQ σ).rsp0 }, rip := b,
    mem := memQ σ p }

open VIRBridge in
/-- **driverCall_q.** The driver's calling contract holds at `cpuQ`, for every store whose one 87-cell region sits below ENV.
  `rep` holds with no bridge from the region's contents: memQ writes each cell from `scaleMem σ` itself. -/
theorem driverCall_q {σ : Store} {p : Int} (b : W) (hR : σ.R = Finmap.singleton p 87) (hpl : Placed σ)
    (hwin : p + 87 ≤ 0x2000000) : S3.DriverCall (layQ σ) (capWords scaleLay p 87) (scaleMem σ) (cpuQ σ p b) where
  stopped := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by
    show S3.rd (memQ σ p) (layQ σ).rsp0 = (layQ σ).ret0
    unfold memQ S3.rd
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [layQ]; intro i j hi hj e; bv_omega)
  cb16 := by
    show S3.rd (memQ σ p) ((layQ σ).cb + 16) = (layQ σ).envLo
    unfold memQ S3.rd
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [layQ]; intro i j hi hj e; bv_omega)
  cb24 := by
    show S3.rd (memQ σ p) ((layQ σ).cb + 24) = (layQ σ).stkLo
    unfold memQ S3.rd
    rw [readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [layQ]; intro i j hi hj e; bv_omega)
  rep := by
    rintro a ⟨q, n, i, hq, hi, rfl⟩
    have hm := Finmap.mem_of_lookup_eq_some hq
    rw [hR, Finmap.mem_singleton] at hm
    rw [hm] at hq ⊢
    rw [hR, Finmap.lookup_singleton_eq] at hq
    obtain rfl := Option.some.inj hq
    have hlt : ∀ j, j < 8 → (cellAddr (scaleLay p) (BitVec.ofNat 64 i) + BitVec.ofNat 64 j).toNat < 0x10000000 :=
      fun j hj => live_ltQ hR hpl hwin ⟨_, ⟨p, 87, i, by rw [hR]; exact Finmap.lookup_singleton_eq, hi, rfl⟩, j, hj, rfl⟩
    show (memQ σ p).readN _ 8 = _
    unfold memQ
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact cells_read _ _ 87 i hi (le_refl _)
    all_goals (simp only [layQ]; intro a b ha hb e; have := hlt b hb; bv_omega)
  words := by
    intro j hj
    rcases j with _ | _ | j
    · show (memQ σ p).readN ((layQ σ).env0 + BitVec.ofNat 64 (8 * 0)) 8 = scaleLay p
      simp only [Nat.mul_zero, BitVec.add_zero]
      unfold memQ
      rw [readN_writeN_apart]
      · exact readN_writeN _ _ _
      simp only [layQ]; intro i j hi hj e; bv_omega
    · show (memQ σ p).readN ((layQ σ).env0 + BitVec.ofNat 64 (8 * 1)) 8 = BitVec.ofNat 64 87
      unfold memQ
      exact readN_writeN _ _ _
    · simp [capWords] at hj
  hi := by simp only [layQ, capWords, List.length_cons, List.length_nil] <;> decide
  stk := by simp only [layQ] <;> decide

/-- A length function that is not constant: push and pop 1, mov 7, every other op 3 (S3's `blen0` still fixes the branch
    encodings, and `blen` clamps at 1). -/
def ilenQ : X86.Op → Nat := fun o => 1 + (match o with | .mov .. => 6 | .push .. => 0 | .pop .. => 0 | _ => 2)
def baseQ : W := 0x7FFFFFFFE000
abbrev CQ : S3.Ctx3 := S3.ctxOf ilenQ TF MF baseQ
def PQ : X86.Program := S3.lower3 ilenQ TF MF baseQ

theorem bytesQ : S3.bytes CQ (S3.allCode CQ TF MF) = 4170 := by decide +kernel

/-- Every code address of the second program is canonical: the code ends below 2^47. -/
theorem hcanonQ : ∀ x i, PQ.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CQ baseQ (S3.allCode CQ TF MF) := X86.at?_mem_at h
  have hb0 : baseQ.toNat = 0x7FFFFFFFE000 := by decide
  have hb := bytesQ
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem stubQ : (layQ σZ).stubRet = baseQ + BitVec.ofNat 64 (S3.bytes CQ (S3.stubHead CQ)) := by decide +kernel
theorem retcQ : X86.canonical (layQ σZ).ret0 = true := by decide +kernel
theorem hEnvQ : 8 * S3.envM MF 2 ≤ (layQ σZ).env0.toNat - (layQ σZ).envLo.toNat := by decide +kernel
theorem hStkQ : 16 * (S3.frD MF + 2) + 8 ≤ (layQ σZ).rsp0.toNat + 8 - (layQ σZ).stkLo.toNat := by decide +kernel
theorem hLQ : (layQ σZ).Ok := layQ_ok (w87_regionAt wZ) (by decide) wZ.wf wZ.placed wZ.cellsInR

/-- The second checked rig. -/
theorem RQ : Rig ilenQ baseQ CQ PQ (layQ σZ) :=
  ⟨rfl, rfl, fun o => show 1 ≤ 1 + _ from Nat.le_add_right 1 _, by rw [bytesQ]; decide, by simp only [layQ] <;> decide, hLQ,
    hcanonQ, retcQ, stubQ, hEnvQ, hStkQ⟩

/-- `hlive` for EVERY W87 world: each such world's region map is σZ's (w87_regionAt), so its live cells are σZ's. -/
theorem hliveAllQ : ∀ σ, W87 σ → ∀ a, VIRBridge.Live σ scaleLay a → (layQ σZ).live a := by
  intro σ hW a ⟨p, n, i, hp, hi, ha⟩
  show VIRBridge.Live σZ scaleLay a
  refine ⟨p, n, i, ?_, hi, ha⟩
  rw [(w87_regionAt wZ).1, ← (w87_regionAt hW).1]
  exact hp

/-- **five_exits at the second rig RQ**, every premise proved. -/
def wFiveQ := five_exits RQ hliveAllQ

/-! ## Each input's machine at both rigs: driverCall at the input's own memory, moved to σZ's layout -/

/-- Every W87 world's region map is σZ's, so its live set and both layouts are σZ's. -/
theorem live_eq {σ : Store} (hW : W87 σ) : VIRBridge.Live σ scaleLay = VIRBridge.Live σZ scaleLay := by
  funext a
  simp only [VIRBridge.Live, (w87_regionAt hW).1, (w87_regionAt wZ).1]
theorem layR_eq {σ : Store} (hW : W87 σ) : layR σ = layR σZ := by simp only [layR, live_eq hW]
theorem layQ_eq {σ : Store} (hW : W87 σ) : layQ σ = layQ σZ := by simp only [layQ, live_eq hW]

theorem hDR {σ : Store} (hW : W87 σ) :
    S3.DriverCall (layR σZ) (capWords scaleLay 0 87) (scaleMem σ) (cpuR σ 0 baseR) := by
  rw [← layR_eq hW]; exact driverCall_r baseR (w87_regionAt hW).1 hW.placed (by decide)
theorem hDQ {σ : Store} (hW : W87 σ) :
    S3.DriverCall (layQ σZ) (capWords scaleLay 0 87) (scaleMem σ) (cpuQ σ 0 baseQ) := by
  rw [← layQ_eq hW]; exact driverCall_q baseQ (w87_regionAt hW).1 hW.placed (by decide)

/-- **five_exits read at the five inputs' machines, rig RZ:** each returns DONE with its CODE word (1, 2, 2, 2, 0). -/
def xTruncZ := wFive.1 _ (hDR w87_wTrunc) rfl
def xMagicZ := wFive.2.1 _ (hDR w87_wMagic) rfl
def xAclZ := wFive.2.2.1 _ (hDR w87_wAcl) rfl
def xRateZ := wFive.2.2.2.1 _ (hDR w87_wRate) rfl
def xEmitZ := wFive.2.2.2.2 _ (hDR w87_wEmit) rfl

/-- **The same at rig RQ.** -/
def xTruncQ := wFiveQ.1 _ (hDQ w87_wTrunc) rfl
def xMagicQ := wFiveQ.2.1 _ (hDQ w87_wMagic) rfl
def xAclQ := wFiveQ.2.2.1 _ (hDQ w87_wAcl) rfl
def xRateQ := wFiveQ.2.2.2.1 _ (hDQ w87_wRate) rfl
def xEmitQ := wFiveQ.2.2.2.2 _ (hDQ w87_wEmit) rfl


/-! ## Row 697: each input's machine RUN, computed: the measured step count. One kernel decide per run, of a TRUE
equation over the five fields the conclusion reads (feedback: a FALSE decide over a run this size aborts the build);
the conclusion then follows by small steps. -/

/-- The five fields Returned and the CODE word read, of the machine `s` run `n` steps of `P`, at layout `L`. -/
def fields (P : X86.Program) (n : Nat) (s : X86.Cpu) (L : S3.Lay3) : Bool × W × W × W × W :=
  ((X86.runP P n s).stopped, (X86.runP P n s).rip, (X86.runP P n s).regs.get .rsp, S3.rd (X86.runP P n s).mem L.cb,
    S3.rd (X86.runP P n s).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)))

theorem fTruncZ : fields PL 70 (cpuR wTrunc 0 baseR) (layR σZ) =
    (false, (layR σZ).ret0, (layR σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 1) := by decide +kernel
theorem runTruncZ : S3.Returned (layR σZ) S3.stDone (X86.runP PL 70 (cpuR wTrunc 0 baseR)) ∧
    S3.rd (X86.runP PL 70 (cpuR wTrunc 0 baseR)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 1 := by
  have h := fTruncZ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fMagicZ : fields PL 601 (cpuR wMagic 0 baseR) (layR σZ) =
    (false, (layR σZ).ret0, (layR σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 2) := by decide +kernel
theorem runMagicZ : S3.Returned (layR σZ) S3.stDone (X86.runP PL 601 (cpuR wMagic 0 baseR)) ∧
    S3.rd (X86.runP PL 601 (cpuR wMagic 0 baseR)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 2 := by
  have h := fMagicZ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fAclZ : fields PL 601 (cpuR wAcl 0 baseR) (layR σZ) =
    (false, (layR σZ).ret0, (layR σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 2) := by decide +kernel
theorem runAclZ : S3.Returned (layR σZ) S3.stDone (X86.runP PL 601 (cpuR wAcl 0 baseR)) ∧
    S3.rd (X86.runP PL 601 (cpuR wAcl 0 baseR)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 2 := by
  have h := fAclZ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fRateZ : fields PL 601 (cpuR wRate 0 baseR) (layR σZ) =
    (false, (layR σZ).ret0, (layR σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 2) := by decide +kernel
theorem runRateZ : S3.Returned (layR σZ) S3.stDone (X86.runP PL 601 (cpuR wRate 0 baseR)) ∧
    S3.rd (X86.runP PL 601 (cpuR wRate 0 baseR)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 2 := by
  have h := fRateZ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fEmitZ : fields PL 661 (cpuR wEmit 0 baseR) (layR σZ) =
    (false, (layR σZ).ret0, (layR σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 0) := by decide +kernel
theorem runEmitZ : S3.Returned (layR σZ) S3.stDone (X86.runP PL 661 (cpuR wEmit 0 baseR)) ∧
    S3.rd (X86.runP PL 661 (cpuR wEmit 0 baseR)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 0 := by
  have h := fEmitZ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fTruncQ : fields PQ 70 (cpuQ wTrunc 0 baseQ) (layQ σZ) =
    (false, (layQ σZ).ret0, (layQ σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 1) := by decide +kernel
theorem runTruncQ : S3.Returned (layQ σZ) S3.stDone (X86.runP PQ 70 (cpuQ wTrunc 0 baseQ)) ∧
    S3.rd (X86.runP PQ 70 (cpuQ wTrunc 0 baseQ)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 1 := by
  have h := fTruncQ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fMagicQ : fields PQ 601 (cpuQ wMagic 0 baseQ) (layQ σZ) =
    (false, (layQ σZ).ret0, (layQ σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 2) := by decide +kernel
theorem runMagicQ : S3.Returned (layQ σZ) S3.stDone (X86.runP PQ 601 (cpuQ wMagic 0 baseQ)) ∧
    S3.rd (X86.runP PQ 601 (cpuQ wMagic 0 baseQ)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 2 := by
  have h := fMagicQ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fAclQ : fields PQ 601 (cpuQ wAcl 0 baseQ) (layQ σZ) =
    (false, (layQ σZ).ret0, (layQ σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 2) := by decide +kernel
theorem runAclQ : S3.Returned (layQ σZ) S3.stDone (X86.runP PQ 601 (cpuQ wAcl 0 baseQ)) ∧
    S3.rd (X86.runP PQ 601 (cpuQ wAcl 0 baseQ)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 2 := by
  have h := fAclQ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fRateQ : fields PQ 601 (cpuQ wRate 0 baseQ) (layQ σZ) =
    (false, (layQ σZ).ret0, (layQ σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 2) := by decide +kernel
theorem runRateQ : S3.Returned (layQ σZ) S3.stDone (X86.runP PQ 601 (cpuQ wRate 0 baseQ)) ∧
    S3.rd (X86.runP PQ 601 (cpuQ wRate 0 baseQ)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 2 := by
  have h := fRateQ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

theorem fEmitQ : fields PQ 661 (cpuQ wEmit 0 baseQ) (layQ σZ) =
    (false, (layQ σZ).ret0, (layQ σZ).rsp0 + 8, S3.stDone, BitVec.ofInt 64 0) := by decide +kernel
theorem runEmitQ : S3.Returned (layQ σZ) S3.stDone (X86.runP PQ 661 (cpuQ wEmit 0 baseQ)) ∧
    S3.rd (X86.runP PQ 661 (cpuQ wEmit 0 baseQ)).mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1)) =
      BitVec.ofInt 64 0 := by
  have h := fEmitQ
  unfold fields at h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h⟩ := Prod.mk.inj h
  obtain ⟨h3, h⟩ := Prod.mk.inj h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h
  refine ⟨?_, h5.trans (by decide)⟩
  unfold S3.Returned
  exact ⟨h1, h2, h3, h4⟩

end RW697
end K7

#print axioms K7.RW697.wFive
#print axioms K7.RW697.wFiveQ
#print axioms K7.RW697.xTruncZ
#print axioms K7.RW697.xMagicZ
#print axioms K7.RW697.xAclZ
#print axioms K7.RW697.xRateZ
#print axioms K7.RW697.xEmitZ
#print axioms K7.RW697.xTruncQ
#print axioms K7.RW697.xMagicQ
#print axioms K7.RW697.xAclQ
#print axioms K7.RW697.xRateQ
#print axioms K7.RW697.xEmitQ
#print axioms K7.RW697.fTruncZ
#print axioms K7.RW697.runTruncZ
#print axioms K7.RW697.fMagicZ
#print axioms K7.RW697.runMagicZ
#print axioms K7.RW697.fAclZ
#print axioms K7.RW697.runAclZ
#print axioms K7.RW697.fRateZ
#print axioms K7.RW697.runRateZ
#print axioms K7.RW697.fEmitZ
#print axioms K7.RW697.runEmitZ
#print axioms K7.RW697.fTruncQ
#print axioms K7.RW697.runTruncQ
#print axioms K7.RW697.fMagicQ
#print axioms K7.RW697.runMagicQ
#print axioms K7.RW697.fAclQ
#print axioms K7.RW697.runAclQ
#print axioms K7.RW697.fRateQ
#print axioms K7.RW697.runRateQ
#print axioms K7.RW697.fEmitQ
#print axioms K7.RW697.runEmitQ
