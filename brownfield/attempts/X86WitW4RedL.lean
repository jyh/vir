/-
  STATUS-vir row 807 (b), part (ii) RED L (the layout's): X86WitW4 with ONE change, env0 one word higher, so the eight words end past envTop: the whole of c-ares ares_create_query 1.12.0 at
  `eTyWj 1 1 4660 1 0` (no OPT path) on the name "a" (X86WitZv's σZ at p0Z, z = 1): a FOUR-region store (name, call, bufp,
  buflenp; call has Lc = z + 18 = 19 cells), its layout with eight argument words, the machine, and the code facts at this
  instance; then `cares_whole_x86j_value` and `cares_whole_x86j_out` applied to every premise, so only the source run stays open. The store facts are
  StoreUnion's generic pair. The call, bufp and buflenp cells hold 0, so the machine writes no word for them: x86lean's memory
  reads 0 where nothing was written.
-/
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Wj
import Brownfield.S2B.X86OutWj
import Brownfield.S2B.BytesBound
import Brownfield.S2B.StoreUnion

namespace Brownfield.S2BW4
open Brownfield.S2BX Brownfield.STU Brownfield.BB
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)

/-! ### The store: σZ ⊎ (call ⊎ (bufp ⊎ buflenp)) -/

def c4 : Int := 0x0D000000
def b4 : Int := 0x0E000000
def l4 : Int := 0x0F000000
/-- The heap region's length at "a" without the OPT record: z + 18. -/
def Lc4 : Nat := 19

def σC4 : Store := fillSt c4 Lc4 0
def σB4 : Store := fillSt b4 1 0
def σL4 : Store := fillSt l4 1 0
def σ4 : Store := σZ ⊎ (σC4 ⊎ (σB4 ⊎ σL4))

theorem rC4 : RegionAt c4 Lc4 (fun _ => 0) σC4 := region_fill _ _ _
theorem rB4 : RegionAt b4 1 (fun _ => 0) σB4 := region_fill _ _ _
theorem rL4 : RegionAt l4 1 (fun _ => 0) σL4 := region_fill _ _ _

theorem wfC4 : σC4.WF := wf_region (by decide) rC4
theorem wfB4 : σB4.WF := wf_region (by decide) rB4
theorem wfL4 : σL4.WF := wf_region (by decide) rL4

theorem aBL4 : Apart σB4 σL4 := apart_region rB4 rL4 (Or.inl (by decide))
theorem aCBL4 : Apart σC4 (σB4 ⊎ σL4) :=
  apart_union_right (apart_region rC4 rB4 (Or.inl (by decide))) (apart_region rC4 rL4 (Or.inl (by decide)))
theorem aZCBL4 : Apart σZ (σC4 ⊎ (σB4 ⊎ σL4)) :=
  apart_union_right (apart_region regionZ rC4 (Or.inl (by decide)))
    (apart_union_right (apart_region regionZ rB4 (Or.inl (by decide))) (apart_region regionZ rL4 (Or.inl (by decide))))

theorem wfBL4 : (σB4 ⊎ σL4).WF := wf_union wfB4 wfL4 aBL4
theorem wfCBL4 : (σC4 ⊎ (σB4 ⊎ σL4)).WF := wf_union wfC4 wfBL4 aCBL4
theorem wf4 : σ4.WF := wf_union wfZ wfCBL4 aZCBL4

theorem pl4 : Placed σ4 :=
  placed_union plZ (placed_union (placed_region rC4 (by decide) (by decide))
    (placed_union (placed_region rB4 (by decide) (by decide)) (placed_region rL4 (by decide) (by decide))))

theorem cl4 : CellsInR σ4 :=
  cells_union clZ (cells_union (cells_region rC4 (fun _ _ => by decide))
    (cells_union (cells_region rB4 (fun _ _ => by decide)) (cells_region rL4 (fun _ _ => by decide))))

theorem wf4u : Store.WF (σ4 ⊎ Store.empty) := by rw [union_empty]; exact wf4
theorem pl4u : Placed (σ4 ⊎ Store.empty) := by rw [union_empty]; exact pl4
theorem cl4u : CellsInR (σ4 ⊎ Store.empty) := by rw [union_empty]; exact cl4
theorem d4 : Store.Disj σ4 Store.empty := disj_empty σ4

theorem hP4 : (RegionAt p0Z 2 fnZ ∗ RegionAt c4 Lc4 (fun _ => 0) ∗ RegionAt b4 1 (fun _ => 0) ∗ RegionAt l4 1 (fun _ => 0)) σ4 :=
  sep_union (disj_of_apart wfZ wfCBL4 aZCBL4) regionZ
    (sep_union (disj_of_apart wfC4 wfBL4 aCBL4) rC4 (sep_union (disj_of_apart wfB4 wfL4 aBL4) rB4 rL4))

theorem hnR4 : (σ4 ⊎ Store.empty).R.lookup p0Z = some 2 := by
  rw [union_empty]; exact lookupR_left (region_lookup regionZ)
theorem hcR4 : (σ4 ⊎ Store.empty).R.lookup c4 = some Lc4 := by
  rw [union_empty]; exact lookupR_right wfZ wfCBL4 aZCBL4 (lookupR_left (region_lookup rC4))
theorem hbR4 : (σ4 ⊎ Store.empty).R.lookup b4 = some 1 := by
  rw [union_empty]; exact lookupR_right wfZ wfCBL4 aZCBL4 (lookupR_right wfC4 wfBL4 aCBL4 (lookupR_left (region_lookup rB4)))
theorem hlR4 : (σ4 ⊎ Store.empty).R.lookup l4 = some 1 := by
  rw [union_empty]
  exact lookupR_right wfZ wfCBL4 aZCBL4 (lookupR_right wfC4 wfBL4 aCBL4 (lookupR_right wfB4 wfL4 aBL4 (region_lookup rL4)))

theorem R4_inv {p : Int} {n : Nat} (h : σ4.R.lookup p = some n) :
    (p = p0Z ∧ n = 2) ∨ (p = c4 ∧ n = Lc4) ∨ (p = b4 ∧ n = 1) ∨ (p = l4 ∧ n = 1) := by
  have h' : (σZ ⊎ (σC4 ⊎ (σB4 ⊎ σL4))).R.lookup p = some n := h
  rcases lookupU h' with h1 | h1
  · exact Or.inl (region_inv regionZ h1)
  rcases lookupU h1 with h2 | h2
  · exact Or.inr (Or.inl (region_inv rC4 h2))
  rcases lookupU h2 with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (region_inv rB4 h3)))
  · exact Or.inr (Or.inr (Or.inr (region_inv rL4 h3)))

/-! ### The layout: eight argument words, live = σ4's 23 cells -/

def lay4 : S3.Lay3 where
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
  live := VIRBridge.Live (σ4 ⊎ Store.empty) scaleLay

theorem lay4_vals : lay4.envLo.toNat = 0x10000000 ∧ lay4.envTop.toNat = 0x10010000 ∧ lay4.stkLo.toNat = 0x20000000 ∧
    lay4.rsp0.toNat = 0x20010000 ∧ lay4.buf.toNat = 0x30000000 ∧ lay4.bufN = 64 ∧ lay4.cb.toNat = 0x40000000 := by
  decide

theorem rngZ4 : ∀ i, i < 2 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)).toNat ≤ 0x78000000 := by decide +kernel
theorem rngC4 : ∀ i, i < Lc4 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay c4) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay c4) (BitVec.ofNat 64 i)).toNat ≤ 0x78000000 := by decide +kernel
theorem rngB4 : ∀ i, i < 1 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay b4) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay b4) (BitVec.ofNat 64 i)).toNat ≤ 0x78000000 := by decide +kernel
theorem rngL4 : ∀ i, i < 1 → 0x60000000 ≤ (VIRC.cellAddr (scaleLay l4) (BitVec.ofNat 64 i)).toNat ∧
    (VIRC.cellAddr (scaleLay l4) (BitVec.ofNat 64 i)).toNat ≤ 0x78000000 := by decide +kernel

/-- Every live cell lies in [0x60000000, 0x78000000]: above the env, stack, buffer and control block. -/
theorem live4_rng {c : W} (h : lay4.live c) : 0x60000000 ≤ c.toNat ∧ c.toNat ≤ 0x78000000 := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rw [union_empty] at hp
  rcases R4_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rngZ4 i hi
  · exact rngC4 i hi
  · exact rngB4 i hi
  · exact rngL4 i hi

theorem lay4_ok : lay4.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := lay4_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := lay4_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := lay4_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨e1, e2, -, -, -, -, -⟩ := lay4_vals
    have hc' := live4_rng hc
    have := region_toNat (by omega) hr
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := lay4_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := lay4_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨-, -, e3, e4, -, -, -⟩ := lay4_vals
    have hc' := live4_rng hc
    have := region_toNat (by omega) hr
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := lay4_vals
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, e5, e6, -⟩ := lay4_vals
    have hc' := live4_rng hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  cb_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, -, -, e7⟩ := lay4_vals
    have hc' := live4_rng hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok wf4u pl4u cl4u).1

/-! ### The machine: the driver's words, the one nonzero live cell, the eight argument words in Γ's order -/

def mem4 : X86.Mem :=
  X86.Mem.empty.writeN lay4.rsp0 lay4.ret0 8
    |>.writeN (lay4.cb + 16) lay4.envLo 8
    |>.writeN (lay4.cb + 24) lay4.stkLo 8
    |>.writeN (scaleLay p0Z) (scaleMem σ4 (scaleLay p0Z)) 8
    |>.writeN lay4.env0 (scaleLay c4) 8
    |>.writeN (lay4.env0 + 8) (BitVec.ofNat 64 Lc4) 8
    |>.writeN (lay4.env0 + 16) (scaleLay l4) 8
    |>.writeN (lay4.env0 + 24) (BitVec.ofNat 64 1) 8
    |>.writeN (lay4.env0 + 32) (scaleLay b4) 8
    |>.writeN (lay4.env0 + 40) (BitVec.ofNat 64 1) 8
    |>.writeN (lay4.env0 + 48) (scaleLay p0Z) 8
    |>.writeN (lay4.env0 + 56) (BitVec.ofNat 64 2) 8

def cpu4 : X86.Cpu :=
  { regs := { r14 := lay4.buf, rbx := lay4.cb, r12 := lay4.env0, rsp := lay4.rsp0 }, rip := base0, mem := mem4 }

theorem repZ4 : ∀ i, i < 2 → mem4.readN (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) 8 =
    scaleMem σ4 (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) := by decide +kernel
theorem repC4 : ∀ i, i < Lc4 → mem4.readN (VIRC.cellAddr (scaleLay c4) (BitVec.ofNat 64 i)) 8 =
    scaleMem σ4 (VIRC.cellAddr (scaleLay c4) (BitVec.ofNat 64 i)) := by decide +kernel
theorem repB4 : ∀ i, i < 1 → mem4.readN (VIRC.cellAddr (scaleLay b4) (BitVec.ofNat 64 i)) 8 =
    scaleMem σ4 (VIRC.cellAddr (scaleLay b4) (BitVec.ofNat 64 i)) := by decide +kernel
theorem repL4 : ∀ i, i < 1 → mem4.readN (VIRC.cellAddr (scaleLay l4) (BitVec.ofNat 64 i)) 8 =
    scaleMem σ4 (VIRC.cellAddr (scaleLay l4) (BitVec.ofNat 64 i)) := by decide +kernel

theorem driverCall4 :
    S3.DriverCall lay4 [scaleLay c4, BitVec.ofNat 64 Lc4, scaleLay l4, BitVec.ofNat 64 1, scaleLay b4, BitVec.ofNat 64 1,
      scaleLay p0Z, BitVec.ofNat 64 2] (scaleMem (σ4 ⊎ Store.empty)) cpu4 where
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
    rcases R4_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact repZ4 i hi
    · exact repC4 i hi
    · exact repB4 i hi
    · exact repL4 i hi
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

theorem hlive4 : ∀ a, VIRBridge.Live (σ4 ⊎ Store.empty) scaleLay a → lay4.live a := fun _ h => h
theorem retc4 : X86.canonical lay4.ret0 = true := by decide

/-! ### The code facts at this instance (CodeWj's, the instance's last word 0) -/

def C4 : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1 base0

theorem hC4 : ∀ o, C4.ilen o ≤ 15 := fun _ => Nat.le_refl _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bound4_lt :
    S3.bytes C4 (S3.entryStub (S3.mainAddr C4) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes)
      + gszB C4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1
      + ((lower2T Γwj (eTyWj 1 1 4660 1 0) []).2.zipIdx.map fun p => gszB C4 p.1.2).sum < 2 ^ 40 := by
  decide +kernel

theorem bytes4_lt : S3.bytes C4 (S3.allCode C4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2
    (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1) < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (bytes_allCode_le hC4 _ _) bound4_lt

theorem hbytes4 : S3.bytes C4 (S3.allCode C4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2
    (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytes4_lt (by decide)

def P4 : X86.Program :=
  S3.lower3u ilen15 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1 base0

theorem hcanon4 : ∀ x i, P4.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm C4 base0 (S3.allCode C4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2
      (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytes4_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMain4 : S3.needW (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1 ≤ lay4.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTbl4 : ∀ x ∈ (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2, S3.needW x.2 ≤ lay4.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stub4 : lay4.stubRet = base0 + BitVec.ofNat 64 (S3.bytes C4 (S3.stubHead C4)) := by decide +kernel

/-! ### The statement at this instance: every premise closed but the source run -/

/-- **cares_whole_x86j_value at "a", no OPT path**: only the source run (`Steps₂ … (.ret a, σ')`, `Atom.eval a = some w`)
    stays a hypothesis. -/
def cares_whole_x86j_value_w4 :=
  cares_whole_x86j_value 1 1 4660 1 0 p0Z c4 b4 l4 2 Lc4 fnZ (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 hz0Z hzLZ (by decide)
    hzeroZ hnzZ hbyteZ (by decide) σ4 Store.empty hP4 d4 wf4u pl4u cl4u hnR4 hcR4 hbR4 hlR4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ilen := ilen15) (base := base0) (C := C4) (p := P4) (Ly := lay4) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytes4 needMain4 needTbl4 lay4_ok hcanon4 retc4 stub4 (cpu := cpu4) driverCall4 rfl hlive4

/-- **cares_whole_x86j_out at "a", no OPT path**: the same 34 premises as the value's, the same arguments; only the
    source run stays a hypothesis. -/
def cares_whole_x86j_out_w4 :=
  cares_whole_x86j_out 1 1 4660 1 0 p0Z c4 b4 l4 2 Lc4 fnZ (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 hz0Z hzLZ (by decide)
    hzeroZ hnzZ hbyteZ (by decide) σ4 Store.empty hP4 d4 wf4u pl4u cl4u hnR4 hcR4 hbR4 hlR4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ilen := ilen15) (base := base0) (C := C4) (p := P4) (Ly := lay4) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytes4 needMain4 needTbl4 lay4_ok hcanon4 retc4 stub4 (cpu := cpu4) driverCall4 rfl hlive4

end Brownfield.S2BW4

#check @Brownfield.S2BW4.cares_whole_x86j_value_w4
#check @Brownfield.S2BW4.cares_whole_x86j_out_w4
#print axioms Brownfield.S2BW4.wf4
#print axioms Brownfield.S2BW4.lay4_ok
#print axioms Brownfield.S2BW4.driverCall4
#print axioms Brownfield.S2BW4.cares_whole_x86j_value_w4
#print axioms Brownfield.S2BW4.cares_whole_x86j_out_w4
