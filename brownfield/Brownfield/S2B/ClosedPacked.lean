/-
  row 1042, its rest (PREDICTIONS-STEPS-Z-PACKED.md, Addendum 6): the step bounds in the length of the string that is there, at closed calls whose strings are NOT empty and
  whose buffer is longer than they are. ONE closed store and machine for five programs: 16 cells at pF that hold "a", NUL, "b", NUL and then 12 times "x", and 4 zero cells at pU.
  - sudo's fixed unescape loop: from is the 16 cells, with two arguments that end at 1 and 3 (Z = 4, Lf = 16); user_args is the 4 cells, size 4. Both of its bounds.
  - strlcpy: src is the 16 cells, "a" (L = 1, Ls = 16); dst is the 4 cells, dsize 4.
  - the three c-ares counts: name is the 16 cells, "a" (z = 1, Ln = 16); the 4 cells are the frame.
  The store facts are StoreUnion's; the layout has X86WitSf's numbers, and its live cells are this store's.
-/
import Brownfield.ClosedCall
import Brownfield.S2B.StoreUnion
import Brownfield.S2B.X86UjStepsZT
import Brownfield.S2B.X86SvStepsZ
import Brownfield.S2B.ClosedKStepsZ2

namespace Brownfield.S2BPK
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.SD (Seg joinS vOfP)
open Brownfield.SL (NoZ)
open Brownfield.S2BX Brownfield.STU
open Brownfield.CK (cntK)
open Brownfield.CRA1 (cntA1)

/-! ### The store -/

def pF : Int := 0x0D000000
def pU : Int := 0x0C000000

/-- "a", NUL, "b", NUL, and "x" from there on. -/
def fF (a : Int) : Int := if a = pF then 97 else if a = pF + 1 then 0 else if a = pF + 2 then 98 else if a = pF + 3 then 0 else 120

def σF : Store := ⟨Finmap.insert pF 97 (Finmap.insert (pF + 1) 0 (Finmap.insert (pF + 2) 98 (Finmap.insert (pF + 3) 0 (Store.fill ∅ pF 120 16)))),
  Finmap.singleton (β := fun _ : Int => Nat) pF 16⟩
def σU : Store := fillSt pU 4 0
def σP : Store := σF ⊎ σU

theorem HF_lookup (a : Int) : σF.H.lookup a = if Store.InRegion a pF 16 then some (fF a) else none := by
  show (Finmap.insert pF 97 (Finmap.insert (pF + 1) 0 (Finmap.insert (pF + 2) 98 (Finmap.insert (pF + 3) 0 (Store.fill ∅ pF 120 16))))).lookup a = _
  by_cases h0 : a = pF
  · subst h0; rw [Finmap.lookup_insert]; simp [Store.InRegion, fF, pF]
  rw [Finmap.lookup_insert_of_ne _ h0]
  by_cases h1 : a = pF + 1
  · subst h1; rw [Finmap.lookup_insert]; simp [Store.InRegion, fF, pF]
  rw [Finmap.lookup_insert_of_ne _ h1]
  by_cases h2 : a = pF + 2
  · subst h2; rw [Finmap.lookup_insert]; simp [Store.InRegion, fF, pF]
  rw [Finmap.lookup_insert_of_ne _ h2]
  by_cases h3 : a = pF + 3
  · subst h3; rw [Finmap.lookup_insert]; simp [Store.InRegion, fF, pF]
  rw [Finmap.lookup_insert_of_ne _ h3, Store.lookup_fill]
  have h : fF a = 120 := by simp only [fF, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
  rw [h]
  simp [Store.InRegion]

theorem fF_byte (a : Int) : 0 ≤ fF a ∧ fF a ≤ 255 := by
  unfold fF
  (repeat' split) <;> decide

theorem fF_range (a : Int) : inRange (fF a) = true := by
  unfold fF
  (repeat' split) <;> decide

theorem rF : RegionAt pF 16 fF σF := ⟨rfl, HF_lookup⟩
theorem rU : RegionAt pU 4 (fun _ => 0) σU := region_fill _ _ _
theorem wfF : σF.WF := wf_region (by decide) rF
theorem wfU : σU.WF := wf_region (by decide) rU
theorem apFU : Apart σF σU := apart_region rF rU (Or.inr (by decide))
theorem dFU : Store.Disj σF σU := disj_of_apart wfF wfU apFU
theorem wfP : σP.WF := wf_union wfF wfU apFU
theorem plP : Placed σP := placed_union (placed_region rF (by decide) (by decide)) (placed_region rU (by decide) (by decide))
theorem clP : CellsInR σP := cells_union (cells_region rF fun a _ => fF_range a) (cells_region rU fun _ _ => by decide)
theorem lookF : σP.R.lookup pF = some 16 := lookupR_left (region_lookup rF)
theorem lookU : σP.R.lookup pU = some 4 := lookupR_right wfF wfU apFU (region_lookup rU)

theorem hP : (RegionAt pF 16 fF ∗ RegionAt pU 4 (fun _ => 0)) σP := sep_union dFU rF rU
theorem wfPu : Store.WF (σP ⊎ Store.empty) := by rw [union_empty]; exact wfP
theorem plPu : Placed (σP ⊎ Store.empty) := by rw [union_empty]; exact plP
theorem clPu : CellsInR (σP ⊎ Store.empty) := by rw [union_empty]; exact clP
theorem lookFu : (σP ⊎ Store.empty).R.lookup pF = some 16 := by rw [union_empty]; exact lookF
theorem lookUu : (σP ⊎ Store.empty).R.lookup pU = some 4 := by rw [union_empty]; exact lookU

theorem RP_inv {p : Int} {n : Nat} (h : σP.R.lookup p = some n) : (p = pF ∧ n = 16) ∨ (p = pU ∧ n = 4) := by
  have h' : (σF ⊎ σU).R.lookup p = some n := h
  rcases lookupU h' with h1 | h1
  · exact Or.inl (region_inv rF h1)
  · exact Or.inr (region_inv rU h1)

/-! ### The layout -/

def layP : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x1000FFE0
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
  buf := 0x30000000
  bufN := 64
  cb := 0x40000000
  stubRet := 0x400023
  live := VIRBridge.Live σP scaleLay

theorem layP_vals : layP.envLo.toNat = 0x10000000 ∧ layP.envTop.toNat = 0x10010000 ∧ layP.stkLo.toNat = 0x20000000 ∧
    layP.rsp0.toNat = 0x20010000 ∧ layP.buf.toNat = 0x30000000 ∧ layP.bufN = 64 ∧ layP.cb.toNat = 0x40000000 := by
  decide

theorem rngF : ∀ i, i < 16 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay pF) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay pF) (BitVec.ofNat 64 i)).toNat ≤ 0x78000000 := by decide +kernel
theorem rngU : ∀ i, i < 4 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay pU) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay pU) (BitVec.ofNat 64 i)).toNat ≤ 0x78000000 := by decide +kernel

/-- Every live cell lies in [0x60000000, 0x78000000]: above the env, stack, buffer and control block. -/
theorem liveP_rng {c : W} (h : layP.live c) : 0x60000000 ≤ c.toNat ∧ c.toNat ≤ 0x78000000 := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rcases RP_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rngF i hi
  · exact rngU i hi

theorem layP_ok : layP.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layP_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layP_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layP_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨e1, e2, -, -, -, -, -⟩ := layP_vals
    have hc' := liveP_rng hc
    have := region_toNat (by omega) hr
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layP_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layP_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨-, -, e3, e4, -, -, -⟩ := layP_vals
    have hc' := liveP_rng hc
    have := region_toNat (by omega) hr
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layP_vals
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, e5, e6, -⟩ := layP_vals
    have hc' := liveP_rng hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  cb_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, -, -, e7⟩ := layP_vals
    have hc' := liveP_rng hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok wfP plP clP).1

/-! ### The machine: the driver's three words, the 16 cells of pF, the four argument words; the cells of pU are 0 and nothing is written for them -/

def memP : X86.Mem :=
  wrCellsSc σP (scaleLay pF) (((X86.Mem.empty.writeN layP.rsp0 layP.ret0 8).writeN (layP.cb + 16) layP.envLo 8).writeN (layP.cb + 24) layP.stkLo 8) 16
    |>.writeN layP.env0 (scaleLay pF) 8
    |>.writeN (layP.env0 + 8) (BitVec.ofNat 64 16) 8
    |>.writeN (layP.env0 + 16) (scaleLay pU) 8
    |>.writeN (layP.env0 + 24) (BitVec.ofNat 64 4) 8

def cpuP : X86.Cpu :=
  { regs := { r14 := layP.buf, rbx := layP.cb, r12 := layP.env0, rsp := layP.rsp0 }, rip := base0, mem := memP }

theorem repF : ∀ i, i < 16 → cpuP.mem.readN (VIRC.cellAddr (scaleLay pF) (BitVec.ofNat 64 i)) 8 =
    scaleMem σP (VIRC.cellAddr (scaleLay pF) (BitVec.ofNat 64 i)) := by decide +kernel
theorem repU : ∀ i, i < 4 → cpuP.mem.readN (VIRC.cellAddr (scaleLay pU) (BitVec.ofNat 64 i)) 8 =
    scaleMem σP (VIRC.cellAddr (scaleLay pU) (BitVec.ofNat 64 i)) := by decide +kernel

theorem driverP : S3.DriverCall layP [scaleLay pF, BitVec.ofNat 64 16, scaleLay pU, BitVec.ofNat 64 4] (scaleMem σP) cpuP where
  stopped := by decide
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide +kernel
  cb16 := by decide +kernel
  cb24 := by decide +kernel
  rep := by
    intro a h
    obtain ⟨p, n, i, hp, hi, rfl⟩ := h
    rcases RP_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact repF i hi
    · exact repU i hi
  words := by
    intro j hj
    match j, hj with
    | 0, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 2, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 3, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by decide
  stk := by decide

/-- For the calls with two capabilities, whose frame is empty. -/
theorem driver2 : S3.DriverCall layP [scaleLay pF, BitVec.ofNat 64 16, scaleLay pU, BitVec.ofNat 64 4] (scaleMem (σP ⊎ Store.empty)) cpuP := by
  rw [union_empty]; exact driverP

/-- For the calls with name's capability alone: the first two argument words of the same machine. -/
theorem driver1 : S3.DriverCall layP [scaleLay pF, BitVec.ofNat 64 16] (scaleMem (σF ⊎ σU)) cpuP :=
  have h := driverP
  ⟨h.stopped, h.r14, h.rbx, h.r12, h.rsp, h.ret, h.cb16, h.cb24, h.rep,
    fun j hj => match j, hj with
      | 0, _ => h.words 0 (by decide)
      | 1, _ => h.words 1 (by decide)
      | n + 2, hj => by simp only [List.length_cons, List.length_nil] at hj; omega,
    by decide, h.stk⟩

theorem live2 : ∀ a, VIRBridge.Live (σP ⊎ Store.empty) scaleLay a → layP.live a := by rw [union_empty]; exact fun _ h => h
theorem live1 : ∀ a, VIRBridge.Live (σF ⊎ σU) scaleLay a → layP.live a := fun _ h => h
theorem retcP : X86.canonical layP.ret0 = true := by decide

/-! ### sudo's fixed unescape loop at size 4, k 2 -/

theorem nz01 : SD.NoZr pF fF 0 1 := fun j h0 h1 => by
  obtain rfl : j = 0 := by omega
  decide

theorem nz23 : SD.NoZr pF fF (1 + 1) 3 := fun j h0 h1 => by
  obtain rfl : j = 2 := by omega
  decide

theorem segP : Seg pF 16 fF 0 [1, 3] :=
  ⟨by decide, by decide, by decide, nz01, by decide, by decide, by decide, nz23, trivial⟩

def CJ : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γuj (eTyUj 4 2) []).2 (lower2T Γuj (eTyUj 4 2) []).1 base0
def PJ : X86.Program := S3.lower3u ilen15 (lower2T Γuj (eTyUj 4 2) []).2 (lower2T Γuj (eTyUj 4 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesJ_lt : S3.bytes CJ (S3.allCode CJ (lower2T Γuj (eTyUj 4 2) []).2 (lower2T Γuj (eTyUj 4 2) []).1) < 2 ^ 40 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainJ : S3.needW (lower2T Γuj (eTyUj 4 2) []).1 ≤ layP.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblJ : ∀ x ∈ (lower2T Γuj (eTyUj 4 2) []).2, S3.needW x.2 ≤ layP.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubJ : layP.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CJ (S3.stubHead CJ)) := by decide +kernel

/-- "a" and "b", packed in the first 4 of 16 cells: at most 96,019 steps. -/
theorem unesc_packed_z_at :
    ∃ σ' mm, mm ≤ 96019 ∧ (∃ ws m', S3.R3 CJ PJ layP (.done ws, m') (X86.runP PJ mm cpuP) ∧
      VIRC.B.VRel (lower2T Γuj (eTyUj 4 2) []).2 scaleLay σ' ujTr (valOf (vOfP (joinS pF fF 0 [1, 3]) (BitVec.ofInt 64 4).toNat)) ws) :=
  unesc_x86j_steps_z pU pF 4 2 4 16 (fun _ => 0) fF [1, 3] (by decide) (by decide) (by decide) (by decide) (List.cons_ne_nil _ _) segP (fun j _ _ => fF_byte _)
    σP Store.empty hP (disj_empty σP) wfPu plPu clPu lookFu lookUu (ilen := ilen15) (base := base0) (C := CJ) (p := PJ) (Ly := layP) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    (Nat.lt_trans bytesJ_lt (by decide)) needMainJ needTblJ layP_ok (Brownfield.CC.canon_of_bytes bytesJ_lt) retcP stubJ (cpu := cpuP) driver2 rfl live2 (by decide) (by decide)

/-- The same call by `unesc_x86j_steps`, in the length of from: at most 329,113. -/
theorem unesc_packed_at :
    ∃ σ' mm, mm ≤ 329113 ∧ (∃ ws m', S3.R3 CJ PJ layP (.done ws, m') (X86.runP PJ mm cpuP) ∧
      VIRC.B.VRel (lower2T Γuj (eTyUj 4 2) []).2 scaleLay σ' ujTr (valOf (vOfP (joinS pF fF 0 [1, 3]) (BitVec.ofInt 64 4).toNat)) ws) :=
  unesc_x86j_steps pU pF 4 2 4 16 (fun _ => 0) fF [1, 3] (by decide) (by decide) (by decide) (by decide) (List.cons_ne_nil _ _) segP (fun j _ _ => fF_byte _)
    σP Store.empty hP (disj_empty σP) wfPu plPu clPu lookFu lookUu (ilen := ilen15) (base := base0) (C := CJ) (p := PJ) (Ly := layP) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    (Nat.lt_trans bytesJ_lt (by decide)) needMainJ needTblJ layP_ok (Brownfield.CC.canon_of_bytes bytesJ_lt) retcP stubJ (cpu := cpuP) driver2 rfl live2 (by decide) (by decide)

/-! ### strlcpy at dsize 4 -/

theorem noz1 : NoZ pF fF 1 := fun j h0 h1 => by
  obtain rfl : j = 0 := by omega
  decide

def CS : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1 base0
def PS : X86.Program := S3.lower3u ilen15 (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesS_lt : S3.bytes CS (S3.allCode CS (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1) < 2 ^ 40 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainS : S3.needW (lower2T Γs (eTyS 4) []).1 ≤ layP.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblS : ∀ x ∈ (lower2T Γs (eTyS 4) []).2, S3.needW x.2 ≤ layP.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubS : layP.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CS (S3.stubHead CS)) := by decide +kernel

/-- "a" in a buffer of 16, dsize 4: at most 21,799 steps (the bound in the buffer's length would say 71,059). -/
theorem strlcpy_packed_z_at :
    ∃ σ' mm, mm ≤ 21799 ∧ (∃ ws m', S3.R3 CS PS layP (.done ws, m') (X86.runP PS mm cpuP) ∧
      VIRC.B.VRel (lower2T Γs (eTyS 4) []).2 scaleLay σ' svTr (valOf (.const (.bits .w64 (BitVec.ofInt 64 1)) : Atom₂)) ws) :=
  strlcpy_x86_steps_z pU pF 4 16 4 fF (fun _ => 0) 1 (by decide) (by decide) (by decide) (by decide) (by decide) noz1 σP Store.empty
    hP (disj_empty σP) wfPu plPu clPu lookFu lookUu (ilen := ilen15) (base := base0) (C := CS) (p := PS) (Ly := layP) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    (Nat.lt_trans bytesS_lt (by decide)) needMainS needTblS layP_ok (Brownfield.CC.canon_of_bytes bytesS_lt) retcP stubS (cpu := cpuP) driver2 rfl live2 (by decide) (by decide)

/-! ### The three c-ares counts on "a" (their programs' facts are X86WitKj's, X86WitKA1j's and ClosedKStepsZ2's) -/

/-- c-ares's count, hardened: at most 5,691 steps (the bound in the buffer's length would say 34,462). -/
theorem kj_packed_z_at :
    ∃ σ' mm, mm ≤ 5691 ∧ (∃ ws m', S3.R3 CKj PKj layP (.done ws, m') (X86.runP PKj mm cpuP) ∧
      VIRC.B.VRel (lower2T Γkj eTyKj []).2 scaleLay σ' kjTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK pF fF 1))) : Atom₂)) ws) :=
  cares_count_x86j_steps_z pF 1 16 fF (by decide) (by decide) (by decide) noz1 (by decide +kernel) (fun j _ _ => fF_byte _) σF σU rF dFU wfP plP clP lookF
    (ilen := ilen15) (base := base0) (C := CKj) (p := PKj) (Ly := layP) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKj needMainKj needTblKj layP_ok hcanonKj
    retcP stubKj (cpu := cpuP) driver1 rfl live1 (by decide) (by decide)

/-- Agent A1's count, hardened: at most 5,691 steps (33,845). -/
theorem ka1j_packed_z_at :
    ∃ σ' mm, mm ≤ 5691 ∧ (∃ ws m', S3.R3 CKA1j PKA1j layP (.done ws, m') (X86.runP PKA1j mm cpuP) ∧
      VIRC.B.VRel (lower2T Γka1j eTyKA1j []).2 scaleLay σ' ka1jTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntA1 pF fF 1))) : Atom₂)) ws) :=
  cares_count_a1_x86j_steps_z pF 1 16 fF (by decide) (by decide) (by decide) noz1 (by decide +kernel) (fun j _ _ => fF_byte _) σF σU rF dFU wfP plP clP lookF
    (ilen := ilen15) (base := base0) (C := CKA1j) (p := PKA1j) (Ly := layP) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKA1j needMainKA1j needTblKA1j layP_ok
    hcanonKA1j retcP stubKA1j (cpu := cpuP) driver1 rfl live1 (by decide) (by decide)

/-- c-ares's count, not hardened: at most 5,178 steps (31,555). -/
theorem kv_packed_z_at :
    ∃ σ' mm, mm ≤ 5178 ∧ (∃ ws m', S3.R3 S2BXK.CKv S2BXK.PKv layP (.done ws, m') (X86.runP S2BXK.PKv mm cpuP) ∧
      VIRC.B.VRel (lower2T Γk eTyK []).2 scaleLay σ' kvTr (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK pF fF 1))) : Atom₂)) ws) :=
  cares_count_x86_steps_z pF 1 16 fF (by decide) (by decide) (by decide) noz1 (by decide +kernel) σF σU rF dFU wfP plP clP lookF
    (ilen := ilen15) (base := base0) (C := S2BXK.CKv) (p := S2BXK.PKv) (Ly := layP) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (Nat.lt_trans S2BXK.bytesKv_lt (by decide))
    S2BXK.needMainKv S2BXK.needTblKv layP_ok (Brownfield.CC.canon_of_bytes S2BXK.bytesKv_lt) retcP S2BXK.stubKv (cpu := cpuP) driver1 rfl live1 (by decide) (by decide)

/-- What the calls return: the two arguments and a blank after each fit in 4; the count of "a" is 3 for all three. -/
theorem packed_values : vOfP (joinS pF fF 0 [1, 3]) (BitVec.ofInt 64 4).toNat = SU.vT ∧ cntK pF fF 1 = 3 ∧ cntA1 pF fF 1 = 3 :=
  ⟨if_pos (by decide +kernel), by decide +kernel, by decide +kernel⟩

end Brownfield.S2BPK

#print axioms Brownfield.S2BPK.layP_ok
#print axioms Brownfield.S2BPK.driverP
#print axioms Brownfield.S2BPK.unesc_packed_z_at
#print axioms Brownfield.S2BPK.unesc_packed_at
#print axioms Brownfield.S2BPK.strlcpy_packed_z_at
#print axioms Brownfield.S2BPK.kj_packed_z_at
#print axioms Brownfield.S2BPK.ka1j_packed_z_at
#print axioms Brownfield.S2BPK.kv_packed_z_at
#print axioms Brownfield.S2BPK.packed_values
