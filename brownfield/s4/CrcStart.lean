/-
  STATUS-vir row 990, its second half (PREDICTIONS-S4-CRC-START.md): the start state that run_crc.c builds, against crc32_x86's `DriverCall`
  (S2B/X86Cv.lean:40), and the layout premise at run_crc.c's addresses. SudoStart.lean's method, for the crc runner.
    start_cells   under crc32_x86's premises on σ (`hinit` among them), DriverCall fixes every buffer cell to fb and every table cell to the
                  table's entry
    layC          run_crc.c's layout; its numbers are typed from the C file's #defines, and start_crc.py checks that the machine meets them
    layC_ok       the layout premise `Lay3.Ok` at these addresses, for every store whose regions start at or after the table's capability
  The `#eval` at the end prints the layout line and the table, from `tl_crc32_cv_crc_table_init` itself, that start_crc.py reads.
-/
import Brownfield.S2B.X86Cv
import Brownfield.S2B.ReadBackT

open VIRC VIRL1 VIRL2 Brownfield.LoaderB

namespace S4CS

/-- **start_cells.** crc32_x86's premises on σ (the buffer's region ∗ the table's region, the table's entries, a frame, the loader's three facts)
    and its `DriverCall`: the word of buffer cell i is `fb (b + i)`, and of table cell j the table's entry j. -/
theorem start_cells {b g : Int} {Lb : Nat} {fb fg : Int → Int} {σ σf : Store}
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = Brownfield.tl_crc32_cv_crc_table_init.getD j 0)
    (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    {L : S3.Lay3} {s : X86.Cpu}
    (hD : S3.DriverCall L [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] (scaleMem (σ ⊎ σf)) s)
    (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a) :
    (∀ i, i < Lb → S3.rd s.mem (cellAddr (scaleLay b) (BitVec.ofNat 64 i)) = BitVec.ofInt 64 (fb (b + i))) ∧
    (∀ j, j < 256 → S3.rd s.mem (cellAddr (scaleLay g) (BitVec.ofNat 64 j)) =
      BitVec.ofInt 64 (Brownfield.tl_crc32_cv_crc_table_init.getD j 0)) := by
  have hM := (loader_ok hw hpl hcl).2
  have hR : VIRBridge.Rep (scaleMem (σ ⊎ σf)) s.mem (VIRBridge.Live (σ ⊎ σf) scaleLay) := fun a ha => hD.rep a (hlive a ha)
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨σ1, σ2, -, rfl, h1, -⟩ := hP
    have hin : Store.InRegion (b + (i : Int)) b Lb := ⟨by omega, by omega⟩
    have hH1 : σ1.H.lookup (b + (i : Int)) = some (fb (b + (i : Int))) := by rw [h1.2, if_pos hin]
    have hmH : (b + (i : Int)) ∈ σ1.H := Finmap.mem_iff.2 ⟨_, hH1⟩
    have hmR : b ∈ σ1.R := by rw [h1.1, Finmap.mem_singleton]
    have hRl : ((σ1 ⊎ σ2) ⊎ σf).R.lookup b = some Lb := by
      show ((σ1.R ∪ σ2.R) ∪ σf.R).lookup b = some Lb
      rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inl hmR)), Finmap.lookup_union_left hmR, h1.1,
        Finmap.lookup_singleton_eq]
    have hHl : ((σ1 ⊎ σ2) ⊎ σf).H.lookup (b + (i : Int)) = some (fb (b + (i : Int))) := by
      show ((σ1.H ∪ σ2.H) ∪ σf.H).lookup (b + (i : Int)) = some (fb (b + (i : Int)))
      rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inl hmH)), Finmap.lookup_union_left hmH, hH1]
    exact VIRBridge.cell_bytes hR hM hRl hi hHl
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) hP hj
    have h := VIRBridge.cell_bytes hR hM hRq hj hHq
    rw [hinit j hj] at h
    exact h

/-! ## The numbers of `run_crc.c` -/

def base : W := 0x200000000000
def envLo : W := 0x200100000000
def envTop : W := 0x200100100000
def env0 : W := 0x2001000FFFE0
def stkLo : W := 0x200110000000
def rsp0 : W := 0x2001100FFFF8
def buf : W := 0x200120000000
def cb : W := 0x200130000000
/-- The table's capability: its region's base in cells. -/
def g : Int := 0x40040000000
/-- The buffer's capability. -/
def b : Int := 0x40060000000

/-- The start state's layout: ENV and STACK 1 MiB each, the result buffer one page; `live` is the theorem's `Live (σ ⊎ σf) scaleLay`. -/
def layC (stubRet ret0 : W) (live : W → Prop) : S3.Lay3 where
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

/-! ## The layout premise -/

theorem region_bd {c a : W} {n : Nat} (hn : c.toNat + n ≤ 2 ^ 64) (h : X86.Region c n a) :
    c.toNat ≤ a.toNat ∧ a.toNat < c.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := c.isLt
  omega

/-- A live byte lies at or above the table's first byte, and below 2 ^ 63. -/
theorem live_bd {σ : Store} (hpl : Placed σ) (hlo : ∀ p n, σ.R.lookup p = some n → g ≤ p) {stubRet ret0 : W} {a : W}
    (h : S3.inLive (layC stubRet ret0 (VIRBridge.Live σ scaleLay)) a) : 8 * 0x40040000000 ≤ a.toNat ∧ a.toNat < 2 ^ 63 := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  obtain ⟨h0, h1⟩ := hpl q n hq
  have h2 := hlo q n hq
  have hg : g = 0x40040000000 := rfl
  have hs : (scaleLay q).toNat = (8 * q).toNat := scaleLay_toNat h0 (by omega)
  have h8 : (((8 * q).toNat : Nat) : Int) = 8 * q := Int.toNat_of_nonneg (by omega)
  have hca : (cellAddr (scaleLay q) (BitVec.ofNat 64 i)).toNat = (8 * q).toNat + 8 * i := by
    rw [cellAddr_toNat _ _ (by rw [hs]; omega), hs]
  have := region_bd (by rw [hca]; omega) hc
  omega

/-- **The layout premise holds at run_crc.c's addresses**, for every store whose regions are placed, well formed, hold in-range cells and
    start at or after the table's capability. -/
theorem layC_ok {σ : Store} (hw : σ.WF) (hpl : Placed σ) (hc : CellsInR σ) (hlo : ∀ p n, σ.R.lookup p = some n → g ≤ p)
    {stubRet ret0 : W} : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).Ok := by
  have e1 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).envLo.toNat = 0x200100000000 := by show envLo.toNat = _; decide
  have e2 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).envTop.toNat = 0x200100100000 := by show envTop.toNat = _; decide
  have e3 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).env0.toNat = 0x2001000FFFE0 := by show env0.toNat = _; decide
  have e4 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).stkLo.toNat = 0x200110000000 := by show stkLo.toNat = _; decide
  have e5 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).rsp0.toNat = 0x2001100FFFF8 := by show rsp0.toNat = _; decide
  have e6 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).buf.toNat = 0x200120000000 := by show buf.toNat = _; decide
  have e7 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).bufN = 2048 := rfl
  have e8 : (layC stubRet ret0 (VIRBridge.Live σ scaleLay)).cb.toNat = 0x200130000000 := by show cb.toNat = _; decide
  have bB : ∀ a, S3.inBuf (layC stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200120000000 ≤ a.toNat ∧ a.toNat < 0x200120000000 + 8 * 2048 := fun a h => by
    have := region_bd (by omega) h; omega
  have bC : ∀ a, S3.inCb (layC stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200130000000 ≤ a.toNat ∧ a.toNat < 0x200130000000 + 32 := fun a h => by
    have := region_bd (by omega) h; omega
  have bL : ∀ a, S3.inLive (layC stubRet ret0 (VIRBridge.Live σ scaleLay)) a → 8 * 0x40040000000 ≤ a.toNat ∧ a.toNat < 2 ^ 63 :=
    fun a h => live_bd hpl hlo h
  have bE : ∀ a, S3.inEnv (layC stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200100000000 ≤ a.toNat ∧ a.toNat < 0x200100100000 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  have bS : ∀ a, S3.inStk (layC stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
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

/-! ## From the non-author read of row 990 (its appendix, copied by a script): `no_zero_word`, `crc_len0`, the `example` that fits
    `layC_ok` to `crc32_x86`; and DriverCall's `hi` and `stk` at these addresses (the read's F5). -/

/-- R1. A region whose length word reads 0 is in no well-formed, placed store: `Placed` gives n ≤ 2 ^ 60, so `BitVec.ofNat 64 n = 0`
    forces n = 0, and `Store.WF.pos` refuses a region of 0 cells. -/
theorem no_zero_word {σ : Store} {p : Int} {n : Nat} (hw : σ.WF) (hpl : Placed σ) (hR : σ.R.lookup p = some n)
    (h0 : BitVec.ofNat 64 n = 0) : False := by
  have h1 := hw.pos p n hR
  obtain ⟨hp0, hpn⟩ := hpl p n hR
  have h2 : n % 2 ^ 64 = 0 := by simpa using congrArg BitVec.toNat h0
  have h3 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h3] at h2
  omega

/-- R3 (SCT4's fourteenth control). The same for crc32_x86's store premises and `DriverCall`: a length word 0 at r12 + 24 is impossible. -/
theorem crc_len0 {g b : Int} {Lb : Nat} {σ σf : Store} {L : S3.Lay3} {s : X86.Cpu}
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hb : (σ ⊎ σf).R.lookup b = some Lb)
    (hD : S3.DriverCall L [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] (scaleMem (σ ⊎ σf)) s)
    (h0 : s.mem.readN (s.regs.get .r12 + BitVec.ofNat 64 (8 * 3)) 8 = 0) : False := by
  have hw3 : s.mem.readN (L.env0 + BitVec.ofNat 64 (8 * 3)) 8 = BitVec.ofNat 64 Lb := hD.words 3 (by simp)
  rw [hD.r12, hw3] at h0
  exact no_zero_word hw hpl hb h0

/-- R5. layC_ok fits crc32_x86's `hL` in the same way. -/
example {σ σf : Store} (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hlo : ∀ q n, (σ ⊎ σf).R.lookup q = some n → S4CS.g ≤ q) (sr r0 : W)
    (ilen : X86.Op → Nat) (base : W) (C : S3.Ctx3) (p : X86.Program) (s : X86.Cpu) : True := by
  have _a := Brownfield.S2BX.crc32_x86 (σ := σ) (σf := σf) (hw := hw) (hpl := hpl) (hcl := hcl) (ilen := ilen) (base := base)
    (C := C) (p := p) (s := s) (L := S4CS.layC sr r0 (VIRBridge.Live (σ ⊎ σf) scaleLay)) (hL := S4CS.layC_ok hw hpl hcl hlo)
    (hlive := fun _ h => h)
  trivial

/-- `DriverCall`'s `hi` and `stk` at run_crc.c's addresses: four words fit below envTop exactly, and the stack holds its 16 bytes. -/
theorem layC_hi_stk {stubRet ret0 : W} {live : W → Prop} :
    (layC stubRet ret0 live).env0.toNat + 8 * 4 ≤ (layC stubRet ret0 live).envTop.toNat ∧
    (layC stubRet ret0 live).stkLo.toNat + 16 ≤ (layC stubRet ret0 live).rsp0.toNat := by
  show env0.toNat + 8 * 4 ≤ envTop.toNat ∧ stkLo.toNat + 16 ≤ rsp0.toNat
  decide

def report : IO Unit := do
  let L := layC 0 0 (fun _ => False)
  IO.println s!"S4-CRC-START-LAYOUT base={base.toNat} envLo={L.envLo.toNat} envTop={L.envTop.toNat} env0={L.env0.toNat} stkLo={L.stkLo.toNat} rsp0={L.rsp0.toNat} buf={L.buf.toNat} bufN={L.bufN} cb={L.cb.toNat} table={(scaleLay g).toNat} table1={(cellAddr (scaleLay g) 1).toNat} data={(scaleLay b).toNat} data1={(cellAddr (scaleLay b) 1).toNat}"
  let t := Brownfield.tl_crc32_cv_crc_table_init
  IO.println s!"S4-CRC-START-TABLE {t.length} {" ".intercalate (t.map toString)}"

end S4CS

#eval S4CS.report

#print axioms S4CS.start_cells
#print axioms S4CS.layC_ok
#print axioms S4CS.no_zero_word
#print axioms S4CS.crc_len0
#print axioms S4CS.layC_hi_stk
