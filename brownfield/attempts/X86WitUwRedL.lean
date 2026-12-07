/-
  STATUS-vir row 830 step B RED L (the layout's): X86WitUw with ONE change, env0 one word higher, so the eight words end past envTop: sudo set_cmnd's FIXED W twin at the instance of
  PRICE-UNESC-W-X86-WITNESS ADDENDUM 1 (ts = [1, 2], s1 = "a", s2 = "b"): a FOUR-region store (NewArgv 4 cells 0, 1, 2, 0 at
  0x0C000000; call, the heap capability, sizeW = 4 zero cells at 0x0D000000; s1 2 cells 97, 0 at 0x0E000000; s2 2 cells
  98, 0 at 0x0F000000), its layout with eight argument words in Γ's order, the machine, and FOUR applications: X1
  `unesc_w_x86j_value`, X2 `unesc_w_x86j_out` (with CodeUw's facts) and the two `_code` statements (hbuf : 35 ≤ 64).
  Only the source run stays open in each. The store facts are StoreUnion's generic pair, plus ONE generic lemma here,
  `region_setW` (a region with one cell set). Zero cells are not written: x86lean's memory reads 0 there.
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS, not addresses, at
  x86 too, so the program is not byte-for-byte sudo's caller.
-/
import Brownfield.S2B.CodeUw
import Brownfield.S2B.StoreUnion

namespace Brownfield.S2BUw
open Brownfield.S2BX Brownfield.STU Brownfield.BB Brownfield.BBU
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SD (NoZr)
open Brownfield.WV (TagsW sizeW)

/-! ### One cell of a region set: the only store lemma StoreUnion does not already give -/

/-- `f` with cell `a` holding `v`. -/
def updW (f : Int → Int) (a v : Int) : Int → Int := fun b => if b = a then v else f b

/-- σ with cell `a` holding `v`; its regions unchanged. -/
def setW (σ : Store) (a v : Int) : Store := ⟨σ.H.insert a v, σ.R⟩

theorem region_setW {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (h : RegionAt p n f σ) {a : Int}
    (ha : Store.InRegion a p n) (v : Int) : RegionAt p n (updW f a v) (setW σ a v) := by
  refine ⟨h.1, fun b => ?_⟩
  show (σ.H.insert a v).lookup b = _
  by_cases hb : b = a
  · subst hb; rw [Finmap.lookup_insert]; simp [updW, ha]
  · rw [Finmap.lookup_insert_of_ne _ hb, h.2 b]; simp [updW, hb]

/-! ### The store: NewArgv ⊎ (call ⊎ (s1 ⊎ s2)) -/

def aNw : Int := 0x0C000000
def aCw : Int := 0x0D000000
def a1w : Int := 0x0E000000
def a2w : Int := 0x0F000000
/-- The heap region's length: sizeW 1 1 [1, 2] = (1 + 1) + (1 + 1). -/
def LcUw : Nat := 4

def fNw : Int → Int := updW (updW (fun _ => 0) (aNw + 1) 1) (aNw + 2) 2
def f1w : Int → Int := updW (fun _ => 0) a1w 97
def f2w : Int → Int := updW (fun _ => 0) a2w 98

def σNw : Store := setW (setW (fillSt aNw 4 0) (aNw + 1) 1) (aNw + 2) 2
def σCw : Store := fillSt aCw LcUw 0
def σ1w : Store := setW (fillSt a1w 2 0) a1w 97
def σ2w : Store := setW (fillSt a2w 2 0) a2w 98
def σw : Store := σNw ⊎ (σCw ⊎ (σ1w ⊎ σ2w))

theorem rNw : RegionAt aNw 4 fNw σNw := region_setW (region_setW (region_fill _ _ _) (by decide) 1) (by decide) 2
theorem rCw : RegionAt aCw LcUw (fun _ => 0) σCw := region_fill _ _ _
theorem r1w : RegionAt a1w 2 f1w σ1w := region_setW (region_fill _ _ _) (by decide) 97
theorem r2w : RegionAt a2w 2 f2w σ2w := region_setW (region_fill _ _ _) (by decide) 98

theorem wfNw : σNw.WF := wf_region (by decide) rNw
theorem wfCw : σCw.WF := wf_region (by decide) rCw
theorem wf1w : σ1w.WF := wf_region (by decide) r1w
theorem wf2w : σ2w.WF := wf_region (by decide) r2w

theorem a12w : Apart σ1w σ2w := apart_region r1w r2w (Or.inl (by decide))
theorem aC12w : Apart σCw (σ1w ⊎ σ2w) :=
  apart_union_right (apart_region rCw r1w (Or.inl (by decide))) (apart_region rCw r2w (Or.inl (by decide)))
theorem aNC12w : Apart σNw (σCw ⊎ (σ1w ⊎ σ2w)) :=
  apart_union_right (apart_region rNw rCw (Or.inl (by decide)))
    (apart_union_right (apart_region rNw r1w (Or.inl (by decide))) (apart_region rNw r2w (Or.inl (by decide))))

theorem wf12w : (σ1w ⊎ σ2w).WF := wf_union wf1w wf2w a12w
theorem wfC12w : (σCw ⊎ (σ1w ⊎ σ2w)).WF := wf_union wfCw wf12w aC12w
theorem wfUw : σw.WF := wf_union wfNw wfC12w aNC12w

theorem plUw : Placed σw :=
  placed_union (placed_region rNw (by decide) (by decide)) (placed_union (placed_region rCw (by decide) (by decide))
    (placed_union (placed_region r1w (by decide) (by decide)) (placed_region r2w (by decide) (by decide))))

theorem clUw : CellsInR σw :=
  cells_union (cells_region rNw (fun a _ => by simp only [fNw, updW]; split_ifs <;> decide))
    (cells_union (cells_region rCw (fun _ _ => by decide))
      (cells_union (cells_region r1w (fun a _ => by simp only [f1w, updW]; split_ifs <;> decide))
        (cells_region r2w (fun a _ => by simp only [f2w, updW]; split_ifs <;> decide))))

theorem wfUwu : Store.WF (σw ⊎ Store.empty) := by rw [union_empty]; exact wfUw
theorem plUwu : Placed (σw ⊎ Store.empty) := by rw [union_empty]; exact plUw
theorem clUwu : CellsInR (σw ⊎ Store.empty) := by rw [union_empty]; exact clUw
theorem dUw : Store.Disj σw Store.empty := disj_empty σw

theorem hPUw : (RegionAt aNw 4 fNw ∗ RegionAt aCw LcUw (fun _ => 0) ∗ RegionAt a1w 2 f1w ∗ RegionAt a2w 2 f2w) σw :=
  sep_union (disj_of_apart wfNw wfC12w aNC12w) rNw
    (sep_union (disj_of_apart wfCw wf12w aC12w) rCw (sep_union (disj_of_apart wf1w wf2w a12w) r1w r2w))

theorem hNRUw : (σw ⊎ Store.empty).R.lookup aNw = some 4 := by
  rw [union_empty]; exact lookupR_left (region_lookup rNw)
theorem hCRUw : (σw ⊎ Store.empty).R.lookup aCw = some LcUw := by
  rw [union_empty]; exact lookupR_right wfNw wfC12w aNC12w (lookupR_left (region_lookup rCw))
theorem h1RUw : (σw ⊎ Store.empty).R.lookup a1w = some 2 := by
  rw [union_empty]; exact lookupR_right wfNw wfC12w aNC12w (lookupR_right wfCw wf12w aC12w (lookupR_left (region_lookup r1w)))
theorem h2RUw : (σw ⊎ Store.empty).R.lookup a2w = some 2 := by
  rw [union_empty]
  exact lookupR_right wfNw wfC12w aNC12w (lookupR_right wfCw wf12w aC12w (lookupR_right wf1w wf2w a12w (region_lookup r2w)))

theorem RUw_inv {p : Int} {n : Nat} (h : σw.R.lookup p = some n) :
    (p = aNw ∧ n = 4) ∨ (p = aCw ∧ n = LcUw) ∨ (p = a1w ∧ n = 2) ∨ (p = a2w ∧ n = 2) := by
  have h' : (σNw ⊎ (σCw ⊎ (σ1w ⊎ σ2w))).R.lookup p = some n := h
  rcases lookupU h' with h1 | h1
  · exact Or.inl (region_inv rNw h1)
  rcases lookupU h1 with h2 | h2
  · exact Or.inr (Or.inl (region_inv rCw h2))
  rcases lookupU h2 with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (region_inv r1w h3)))
  · exact Or.inr (Or.inr (Or.inr (region_inv r2w h3)))

/-! ### The store's premises (the W triple's) at this instance -/

theorem hTUw : TagsW aNw 4 fNw [1, 2] := by unfold TagsW; decide

theorem hbyte1Uw : ∀ j, 0 ≤ j → j < ((2 : Nat) : Int) → 0 ≤ f1w (a1w + j) ∧ f1w (a1w + j) ≤ 255 := fun j h0 h1 => by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> decide

theorem hbyte2Uw : ∀ j, 0 ≤ j → j < ((2 : Nat) : Int) → 0 ≤ f2w (a2w + j) ∧ f2w (a2w + j) ≤ 255 := fun j h0 h1 => by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> decide

theorem hzz1Uw : BitVec.ofInt 8 (f1w (a1w + 1)) = 0 := by decide
theorem hzz2Uw : BitVec.ofInt 8 (f2w (a2w + 1)) = 0 := by decide

theorem hnz1Uw : NoZr a1w f1w 0 1 := fun j h0 h1 => by
  have hj : j = 0 := by omega
  subst hj
  decide

theorem hnz2Uw : NoZr a2w f2w 0 1 := fun j h0 h1 => by
  have hj : j = 0 := by omega
  subst hj
  decide

/-! ### The layout: eight argument words, live = σw's 12 cells -/

def layUw : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x1000FFC8
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
  buf := 0x30000000
  bufN := 64
  cb := 0x40000000
  stubRet := 0x400023
  live := VIRBridge.Live (σw ⊎ Store.empty) scaleLay

theorem layUw_vals : layUw.envLo.toNat = 0x10000000 ∧ layUw.envTop.toNat = 0x10010000 ∧ layUw.stkLo.toNat = 0x20000000 ∧
    layUw.rsp0.toNat = 0x20010000 ∧ layUw.buf.toNat = 0x30000000 ∧ layUw.bufN = 64 ∧ layUw.cb.toNat = 0x40000000 := by
  decide

theorem rngNUw : ∀ i, i < 4 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 i)).toNat ≤ 0x79000000 := by decide +kernel
theorem rngCUw : ∀ i, i < LcUw → 0x60000000 ≤ (VIRC.cellAddr (scaleLay aCw) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay aCw) (BitVec.ofNat 64 i)).toNat ≤ 0x79000000 := by decide +kernel
theorem rng1Uw : ∀ i, i < 2 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay a1w) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay a1w) (BitVec.ofNat 64 i)).toNat ≤ 0x79000000 := by decide +kernel
theorem rng2Uw : ∀ i, i < 2 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay a2w) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay a2w) (BitVec.ofNat 64 i)).toNat ≤ 0x79000000 := by decide +kernel

/-- Every live cell lies in [0x60000000, 0x79000000]: above the env, stack, buffer and control block. -/
theorem liveUw_rng {c : W} (h : layUw.live c) : 0x60000000 ≤ c.toNat ∧ c.toNat ≤ 0x79000000 := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rw [union_empty] at hp
  rcases RUw_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rngNUw i hi
  · exact rngCUw i hi
  · exact rng1Uw i hi
  · exact rng2Uw i hi

theorem layUw_ok : layUw.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layUw_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layUw_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layUw_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨e1, e2, -, -, -, -, -⟩ := layUw_vals
    have hc' := liveUw_rng hc
    have := region_toNat (by omega) hr
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layUw_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layUw_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨-, -, e3, e4, -, -, -⟩ := layUw_vals
    have hc' := liveUw_rng hc
    have := region_toNat (by omega) hr
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layUw_vals
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, e5, e6, -⟩ := layUw_vals
    have hc' := liveUw_rng hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  cb_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, -, -, e7⟩ := layUw_vals
    have hc' := liveUw_rng hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok wfUwu plUwu clUwu).1

/-! ### The machine: the driver's words, the four nonzero live cells, the eight argument words in Γ's order -/

def memUw : X86.Mem :=
  X86.Mem.empty.writeN layUw.rsp0 layUw.ret0 8
    |>.writeN (layUw.cb + 16) layUw.envLo 8
    |>.writeN (layUw.cb + 24) layUw.stkLo 8
    |>.writeN (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 1)) (scaleMem σw (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 1))) 8
    |>.writeN (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 2)) (scaleMem σw (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 2))) 8
    |>.writeN (scaleLay a1w) (scaleMem σw (scaleLay a1w)) 8
    |>.writeN (scaleLay a2w) (scaleMem σw (scaleLay a2w)) 8
    |>.writeN layUw.env0 (scaleLay a2w) 8
    |>.writeN (layUw.env0 + 8) (BitVec.ofNat 64 2) 8
    |>.writeN (layUw.env0 + 16) (scaleLay a1w) 8
    |>.writeN (layUw.env0 + 24) (BitVec.ofNat 64 2) 8
    |>.writeN (layUw.env0 + 32) (scaleLay aCw) 8
    |>.writeN (layUw.env0 + 40) (BitVec.ofNat 64 LcUw) 8
    |>.writeN (layUw.env0 + 48) (scaleLay aNw) 8
    |>.writeN (layUw.env0 + 56) (BitVec.ofNat 64 4) 8

def cpuUw : X86.Cpu :=
  { regs := { r14 := layUw.buf, rbx := layUw.cb, r12 := layUw.env0, rsp := layUw.rsp0 }, rip := base0, mem := memUw }

theorem repNUw : ∀ i, i < 4 → memUw.readN (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 i)) 8 =
    scaleMem σw (VIRC.cellAddr (scaleLay aNw) (BitVec.ofNat 64 i)) := by decide +kernel
theorem repCUw : ∀ i, i < LcUw → memUw.readN (VIRC.cellAddr (scaleLay aCw) (BitVec.ofNat 64 i)) 8 =
    scaleMem σw (VIRC.cellAddr (scaleLay aCw) (BitVec.ofNat 64 i)) := by decide +kernel
theorem rep1Uw : ∀ i, i < 2 → memUw.readN (VIRC.cellAddr (scaleLay a1w) (BitVec.ofNat 64 i)) 8 =
    scaleMem σw (VIRC.cellAddr (scaleLay a1w) (BitVec.ofNat 64 i)) := by decide +kernel
theorem rep2Uw : ∀ i, i < 2 → memUw.readN (VIRC.cellAddr (scaleLay a2w) (BitVec.ofNat 64 i)) 8 =
    scaleMem σw (VIRC.cellAddr (scaleLay a2w) (BitVec.ofNat 64 i)) := by decide +kernel

theorem driverCallUw :
    S3.DriverCall layUw [scaleLay a2w, BitVec.ofNat 64 2, scaleLay a1w, BitVec.ofNat 64 2, scaleLay aCw, BitVec.ofNat 64 LcUw,
      scaleLay aNw, BitVec.ofNat 64 4] (scaleMem (σw ⊎ Store.empty)) cpuUw where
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
    rw [union_empty] at hp ⊢
    rcases RUw_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact repNUw i hi
    · exact repCUw i hi
    · exact rep1Uw i hi
    · exact rep2Uw i hi
  words := by
    intro j hj
    match j, hj with
    | 0, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 2, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 3, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 4, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 5, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 6, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 7, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | n + 8, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by decide
  stk := by decide

theorem hliveUw : ∀ a, VIRBridge.Live (σw ⊎ Store.empty) scaleLay a → layUw.live a := fun _ h => h
theorem retcUw : X86.canonical layUw.ret0 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubUw : layUw.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUw (S3.stubHead CUw)) := by decide +kernel

theorem needMainLUw : S3.needW (lower2T Γuw eTyUw []).1 ≤ layUw.bufN := Nat.le_trans needMainUw (by decide)
theorem needTblLUw : ∀ x ∈ (lower2T Γuw eTyUw []).2, S3.needW x.2 ≤ layUw.bufN :=
  fun x hx => Nat.le_trans (needTblUw x hx) (by decide)

/-! ### The four statements at this instance: every premise closed but the source run -/

/-- **unesc_w_x86j_value (X1) at ts = [1, 2], s1 = "a", s2 = "b"**: only the source run stays a hypothesis. -/
def unesc_w_x86j_value_u4 :=
  unesc_w_x86j_value aNw aCw a1w a2w 4 LcUw 2 2 fNw f1w f2w (fun _ => 0) [1, 2] 1 1 hTUw (List.cons_ne_nil _ _)
    hbyte1Uw hbyte2Uw (by decide) (by decide) (by decide) hzz1Uw hnz1Uw (by decide) (by decide) (by decide) hzz2Uw hnz2Uw
    (by decide) (by decide) σw Store.empty hPUw dUw wfUwu plUwu clUwu hNRUw hCRUw h1RUw h2RUw
    (ilen := ilen15) (base := base0) (C := CUw) (p := PUw) (Ly := layUw) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesUw needMainLUw needTblLUw layUw_ok hcanonUw retcUw stubUw (cpu := cpuUw) driverCallUw rfl hliveUw

/-- **unesc_w_x86j_out (X2) at the same instance**: the same premises, the same arguments. -/
def unesc_w_x86j_out_u4 :=
  unesc_w_x86j_out aNw aCw a1w a2w 4 LcUw 2 2 fNw f1w f2w (fun _ => 0) [1, 2] 1 1 hTUw (List.cons_ne_nil _ _)
    hbyte1Uw hbyte2Uw (by decide) (by decide) (by decide) hzz1Uw hnz1Uw (by decide) (by decide) (by decide) hzz2Uw hnz2Uw
    (by decide) (by decide) σw Store.empty hPUw dUw wfUwu plUwu clUwu hNRUw hCRUw h1RUw h2RUw
    (ilen := ilen15) (base := base0) (C := CUw) (p := PUw) (Ly := layUw) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesUw needMainLUw needTblLUw layUw_ok hcanonUw retcUw stubUw (cpu := cpuUw) driverCallUw rfl hliveUw

/-- **unesc_w_x86j_value_code at the same instance**: the layout's buffer, 64 words, covers the need 35. -/
def unesc_w_x86j_value_code_u4 :=
  unesc_w_x86j_value_code aNw aCw a1w a2w 4 LcUw 2 2 fNw f1w f2w (fun _ => 0) [1, 2] 1 1 hTUw (List.cons_ne_nil _ _)
    hbyte1Uw hbyte2Uw (by decide) (by decide) (by decide) hzz1Uw hnz1Uw (by decide) (by decide) (by decide) hzz2Uw hnz2Uw
    (by decide) (by decide) σw Store.empty hPUw dUw wfUwu plUwu clUwu hNRUw hCRUw h1RUw h2RUw
    (Ly := layUw) (by decide) layUw_ok retcUw stubUw (cpu := cpuUw) driverCallUw rfl hliveUw

/-- **unesc_w_x86j_out_code at the same instance.** -/
def unesc_w_x86j_out_code_u4 :=
  unesc_w_x86j_out_code aNw aCw a1w a2w 4 LcUw 2 2 fNw f1w f2w (fun _ => 0) [1, 2] 1 1 hTUw (List.cons_ne_nil _ _)
    hbyte1Uw hbyte2Uw (by decide) (by decide) (by decide) hzz1Uw hnz1Uw (by decide) (by decide) (by decide) hzz2Uw hnz2Uw
    (by decide) (by decide) σw Store.empty hPUw dUw wfUwu plUwu clUwu hNRUw hCRUw h1RUw h2RUw
    (Ly := layUw) (by decide) layUw_ok retcUw stubUw (cpu := cpuUw) driverCallUw rfl hliveUw

end Brownfield.S2BUw

#check @Brownfield.S2BUw.unesc_w_x86j_value_u4
#check @Brownfield.S2BUw.unesc_w_x86j_out_u4
#check @Brownfield.S2BUw.unesc_w_x86j_value_code_u4
#check @Brownfield.S2BUw.unesc_w_x86j_out_code_u4
#print axioms Brownfield.S2BUw.region_setW
#print axioms Brownfield.S2BUw.wfUw
#print axioms Brownfield.S2BUw.layUw_ok
#print axioms Brownfield.S2BUw.driverCallUw
#print axioms Brownfield.S2BUw.unesc_w_x86j_value_u4
#print axioms Brownfield.S2BUw.unesc_w_x86j_out_u4
#print axioms Brownfield.S2BUw.unesc_w_x86j_value_code_u4
#print axioms Brownfield.S2BUw.unesc_w_x86j_out_code_u4
