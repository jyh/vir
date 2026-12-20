/-
  STATUS-vir row 990 (PREDICTIONS-S4-SUDO-START.md): the start state that run_sudo.c builds, against the `DriverCall` of the three theorems
  `unesc_x86`, `unesc_x86j_out` and `unesc_p1_x86_value`.
    start_cells   in every machine in that DriverCall, under the theorems' own premises on σ, the word of cell i of each region is its cell i
    layU          run_sudo.c's layout; its numbers are typed from the C file's #defines, and start_sudo.py checks that the machine meets them
  The `#eval` at the end prints the layout line that start_sudo.py reads.
-/
import Brownfield.S2B.X86Uv
import Brownfield.S2B.X86Up
import Brownfield.S2B.X86OutUj

open VIRC VIRL1 VIRL2 Brownfield.LoaderB

namespace S4SS

/-- **start_cells.** The theorems' premises on σ (the arguments' region ∗ user_args' region, a frame, the loader's three facts) and their
    `DriverCall`: the word of cell i of the arguments is `ff (fr + i)`, and of user_args `fu (ua + i)`. -/
theorem start_cells {fr ua : Int} {Lu Lf : Nat} {fu ff : Int → Int} {σ σf : Store}
    (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    {Ly : S3.Lay3} {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem (σ ⊎ σf)) cpu)
    (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    (∀ i, i < Lf → S3.rd cpu.mem (cellAddr (scaleLay fr) (BitVec.ofNat 64 i)) = BitVec.ofInt 64 (ff (fr + i))) ∧
    (∀ i, i < Lu → S3.rd cpu.mem (cellAddr (scaleLay ua) (BitVec.ofNat 64 i)) = BitVec.ofInt 64 (fu (ua + i))) := by
  have hM := (loader_ok hw hpl hcl).2
  have hR : VIRBridge.Rep (scaleMem (σ ⊎ σf)) cpu.mem (VIRBridge.Live (σ ⊎ σf) scaleLay) := fun a ha => hD.rep a (hlive a ha)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨σ1, σ2, -, rfl, h1, -⟩ := hP
    have hin : Store.InRegion (fr + (i : Int)) fr Lf := ⟨by omega, by omega⟩
    have hH1 : σ1.H.lookup (fr + (i : Int)) = some (ff (fr + (i : Int))) := by rw [h1.2, if_pos hin]
    have hmH : (fr + (i : Int)) ∈ σ1.H := Finmap.mem_iff.2 ⟨_, hH1⟩
    have hmR : fr ∈ σ1.R := by rw [h1.1, Finmap.mem_singleton]
    have hRl : ((σ1 ⊎ σ2) ⊎ σf).R.lookup fr = some Lf := by
      show ((σ1.R ∪ σ2.R) ∪ σf.R).lookup fr = some Lf
      rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inl hmR)), Finmap.lookup_union_left hmR, h1.1,
        Finmap.lookup_singleton_eq]
    have hHl : ((σ1 ⊎ σ2) ⊎ σf).H.lookup (fr + (i : Int)) = some (ff (fr + (i : Int))) := by
      show ((σ1.H ∪ σ2.H) ∪ σf.H).lookup (fr + (i : Int)) = some (ff (fr + (i : Int)))
      rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inl hmH)), Finmap.lookup_union_left hmH, hH1]
    exact VIRBridge.cell_bytes hR hM hRl hi hHl
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) hP hi
    exact VIRBridge.cell_bytes hR hM hRq hi hHq

/-! ## The numbers of `run_sudo.c` -/

def base : W := 0x200000000000
def envLo : W := 0x200100000000
def envTop : W := 0x200100100000
def env0 : W := 0x2001000FFFE0
def stkLo : W := 0x200110000000
def rsp0 : W := 0x2001100FFFF8
def buf : W := 0x200120000000
def cb : W := 0x200130000000
/-- The arguments' capability: their region's base in cells. -/
def fr : Int := 0x40040000200
/-- user_args' capability. -/
def ua : Int := 0x40060000200

/-- The start state's layout: ENV and STACK 1 MiB each, the result buffer one page; `live` is the theorems' `Live (σ ⊎ σf) scaleLay`. -/
def layU (stubRet ret0 : W) (live : W → Prop) : S3.Lay3 where
  envLo := envLo
  envTop := envTop
  env0 := env0
  stkLo := stkLo
  rsp0 := rsp0
  ret0 := ret0
  buf := buf
  bufN := 2048
  cb := cb
  stubRet := stubRet
  live := live

/-! ## The layout premise (addendum 1 of the predictions) -/

theorem region_bd {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

/-- A live byte lies at or above the first region's first byte, and below 2 ^ 63. -/
theorem live_bd {σ : Store} (hpl : Placed σ) (hlo : ∀ p n, σ.R.lookup p = some n → fr ≤ p) {stubRet ret0 : W} {a : W}
    (h : S3.inLive (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a) : 8 * 0x40040000200 ≤ a.toNat ∧ a.toNat < 2 ^ 63 := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  obtain ⟨h0, h1⟩ := hpl q n hq
  have h2 := hlo q n hq
  have hfr : fr = 0x40040000200 := rfl
  have hs : (scaleLay q).toNat = (8 * q).toNat := scaleLay_toNat h0 (by omega)
  have h8 : (((8 * q).toNat : Nat) : Int) = 8 * q := Int.toNat_of_nonneg (by omega)
  have hca : (cellAddr (scaleLay q) (BitVec.ofNat 64 i)).toNat = (8 * q).toNat + 8 * i := by
    rw [cellAddr_toNat _ _ (by rw [hs]; omega), hs]
  have := region_bd (by rw [hca]; omega) hc
  omega

/-- **The layout premise holds at run_sudo.c's addresses**, for every store whose regions are placed, well formed, hold in-range cells and
    start at or after the arguments' capability. -/
theorem layU_ok {σ : Store} (hw : σ.WF) (hpl : Placed σ) (hc : CellsInR σ) (hlo : ∀ p n, σ.R.lookup p = some n → fr ≤ p)
    {stubRet ret0 : W} : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).Ok := by
  have e1 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).envLo.toNat = 0x200100000000 := by show envLo.toNat = _; decide
  have e2 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).envTop.toNat = 0x200100100000 := by show envTop.toNat = _; decide
  have e3 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).env0.toNat = 0x2001000FFFE0 := by show env0.toNat = _; decide
  have e4 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).stkLo.toNat = 0x200110000000 := by show stkLo.toNat = _; decide
  have e5 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).rsp0.toNat = 0x2001100FFFF8 := by show rsp0.toNat = _; decide
  have e6 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).buf.toNat = 0x200120000000 := by show buf.toNat = _; decide
  have e7 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).bufN = 2048 := rfl
  have e8 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).cb.toNat = 0x200130000000 := by show cb.toNat = _; decide
  have bB : ∀ a, S3.inBuf (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200120000000 ≤ a.toNat ∧ a.toNat < 0x200120000000 + 8 * 2048 := fun a h => by
    have := region_bd (by omega) h; omega
  have bC : ∀ a, S3.inCb (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200130000000 ≤ a.toNat ∧ a.toNat < 0x200130000000 + 32 := fun a h => by
    have := region_bd (by omega) h; omega
  have bL : ∀ a, S3.inLive (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a → 8 * 0x40040000200 ≤ a.toNat ∧ a.toNat < 2 ^ 63 :=
    fun a h => live_bd hpl hlo h
  have bE : ∀ a, S3.inEnv (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200100000000 ≤ a.toNat ∧ a.toNat < 0x200100100000 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  have bS : ∀ a, S3.inStk (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200110000000 ≤ a.toNat ∧ a.toNat < 0x2001100FFFF8 + 8 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  exact {
    env_nowrap := by omega
    stk_nowrap := by omega
    stk_lo_le := by omega
    env0_le_top := by omega
    envlo_le_env0 := by omega
    buf_nowrap := by omega
    cb_nowrap := by omega
    env_stk := fun a h h' => by have := bE a h; have := bS a h'; omega
    env_buf := fun a h h' => by have := bE a h; have := bB a h'; omega
    env_cb := fun a h h' => by have := bE a h; have := bC a h'; omega
    env_live := fun a h h' => by have := bE a h; have := bL a h'; omega
    stk_buf := fun a h h' => by have := bS a h; have := bB a h'; omega
    stk_cb := fun a h h' => by have := bS a h; have := bC a h'; omega
    stk_live := fun a h h' => by have := bS a h; have := bL a h'; omega
    buf_cb := fun a h h' => by have := bB a h; have := bC a h'; omega
    buf_live := fun a h h' => by have := bB a h; have := bL a h'; omega
    cb_live := fun a h h' => by have := bC a h; have := bL a h'; omega
    live_sep := VIRBridge.sep_of_layout (loader_ok hw hpl hc).1 }

def report : IO Unit := do
  let L := layU 0 0 (fun _ => False)
  IO.println s!"S4-SUDO-START-LAYOUT base={base.toNat} envLo={L.envLo.toNat} envTop={L.envTop.toNat} env0={L.env0.toNat} stkLo={L.stkLo.toNat} rsp0={L.rsp0.toNat} buf={L.buf.toNat} bufN={L.bufN} cb={L.cb.toNat} args={(scaleLay fr).toNat} args1={(cellAddr (scaleLay fr) 1).toNat} user={(scaleLay ua).toNat} user1={(cellAddr (scaleLay ua) 1).toNat}"

end S4SS

#eval S4SS.report

#print axioms S4SS.start_cells
#print axioms S4SS.layU_ok
