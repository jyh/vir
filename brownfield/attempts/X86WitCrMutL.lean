-- MUTANT (row 744 step 5, GV3 red 8): X86WitCr with the table length argument word written as 255
/-
  STATUS-vir row 744 step 5 (PREDICTIONS-HARDENED-GS-5): a CLOSED witness of `crc32_x86` (row 580(b)) and of
  `crc32_x86_of_gen` (the same statement re-derived from G), zlib crc32_z through the x86 edge, at crc = 0, len = 2 on the
  buffer "a" (X86WitZv's σZ: bytes 97, 0 at p0Z, Lb = 2) and a 256-cell table region at gTCr = 0x0E000000 holding zlib's CRC
  table. New here:
  - the table store, built by inserting the 256 values (`insTCr`, its lookup lemma proved as `Store.lookup_fill` is: bf-573),
    the joint store σCr = σZ ⊎ σTCr and its facts, the region fact in the statement's order (buffer first), `hinit`;
  - the layout `layCr` (laySc's numbers; live = σCr's 258 cells) and the machine: the driver words, the 2 + 256 cells
    (`wrCellsSc`), the arguments [scaleLay gTCr, 256, scaleLay p0Z, 2] (the table first, as the statement orders them);
  - the code facts for eTy 0 2 (an exact count, 241,175 bytes, then the bound); the source run (it returns at step 122 with
    bits 1,027,557,401 = zlib's crc32(b'a\0'), bf-573); the two `example`s; the closed application, the walk and main side.
  The red is attempts/X86WitCrMutL.lean (the table length argument word written as 255).
-/
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86GenCS

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-! ### the table store -/

/-- k cells from p, cell j holding vals[j] (0 past the list), inserted into the empty map. -/
def insTCr (vals : List Int) (p : Int) : Nat → Finmap (fun _ : Int => Int)
  | 0 => ∅
  | k + 1 => (insTCr vals p k).insert (p + k) (vals.getD k 0)

theorem lookup_insTCr (vals : List Int) (p : Int) : ∀ (k : Nat) (a : Int),
    (insTCr vals p k).lookup a = if p ≤ a ∧ a < p + k then some (vals.getD (a - p).toNat 0) else none
  | 0, a => by
    simp only [insTCr, Finmap.lookup_empty]
    split_ifs with hc
    · omega
    · rfl
  | k + 1, a => by
    rw [insTCr]
    by_cases ha : a = p + k
    · subst ha
      rw [Finmap.lookup_insert]
      split_ifs with hc
      · have e : (p + (k : Int) - p).toNat = k := by omega
        rw [e]
      · push_cast at hc; omega
    · rw [Finmap.lookup_insert_of_ne _ ha, lookup_insTCr vals p k a]
      split_ifs with h₁ h₂ h₂ <;> first | rfl | (push_cast at *; omega)

def gTCr : Int := 0x0E000000

/-- The table region's contents: cell gTCr + j holds the CRC table's entry j. -/
def fgCr (a : Int) : Int := tl_crc32_cv_crc_table_init.getD (a - gTCr).toNat 0

/-- The table's 256 cells, named. Not irreducible: the source run's `rfl`s read the table out of the store (bf-576); the
declarations whose defeq unfolds the 256 inserts carry `maxRecDepth` instead (bf-574's depth errors). -/
def HTCr : Finmap (fun _ : Int => Int) := insTCr tl_crc32_cv_crc_table_init gTCr 256

def σTCr : Store := ⟨HTCr, Finmap.singleton (β := fun _ : Int => Nat) gTCr 256⟩
def σCr : Store := σZ ⊎ σTCr

theorem RTCr_lookup : σTCr.R.lookup gTCr = some 256 := Finmap.lookup_singleton_eq

theorem RTCr_inv {p : Int} {n : Nat} (h : σTCr.R.lookup p = some n) : p = gTCr ∧ n = 256 := by
  by_cases hp : p = gTCr
  · subst hp; rw [RTCr_lookup] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · have : σTCr.R.lookup p = none := Finmap.lookup_eq_none.mpr (by simp [σTCr, Finmap.mem_singleton, hp])
    rw [this] at h; cases h

set_option maxRecDepth 200000 in
theorem HTCr_lookup (a : Int) : σTCr.H.lookup a = if Store.InRegion a gTCr 256 then some (fgCr a) else none := by
  show HTCr.lookup a = _
  rw [HTCr, lookup_insTCr]
  by_cases hc : gTCr ≤ a ∧ a < gTCr + ((256 : Nat) : Int)
  · have hc' : Store.InRegion a gTCr 256 := hc
    simp only [if_pos hc, if_pos hc', fgCr]
  · have hc' : ¬ Store.InRegion a gTCr 256 := hc
    simp only [if_neg hc, if_neg hc']

theorem regionTCr : RegionAt gTCr 256 fgCr σTCr := ⟨rfl, HTCr_lookup⟩

theorem memTCr_iff (a : Int) : a ∈ σTCr.H ↔ Store.InRegion a gTCr 256 := by
  rw [Finmap.mem_iff, HTCr_lookup]
  by_cases hc : Store.InRegion a gTCr 256
  · simp [hc]
  · simp [hc]

theorem apartZT (a : Int) (h1 : Store.InRegion a p0Z 2) (h2 : Store.InRegion a gTCr 256) : False := by
  simp only [Store.InRegion, p0Z, gTCr] at h1 h2
  omega

set_option maxRecDepth 200000 in
theorem dZT : Store.Disj σZ σTCr := by
  refine ⟨fun a h1 h2 => apartZT a ((memZSc_iff a).1 h1) ((memTCr_iff a).1 h2), fun p h1 h2 => ?_⟩
  have e1 : p = p0Z := by simpa [σZ, Finmap.mem_singleton] using h1
  have e2 : p = gTCr := by simpa [σTCr, Finmap.mem_singleton] using h2
  rw [e1] at e2
  exact absurd e2 (by decide)

theorem RCr_p0 : σCr.R.lookup p0Z = some 2 := by
  show (σZ.R ∪ σTCr.R).lookup p0Z = _
  rw [Finmap.lookup_union_left (by simp [σZ, Finmap.mem_singleton])]
  exact RZ_lookup

theorem RCr_gT : σCr.R.lookup gTCr = some 256 := by
  show (σZ.R ∪ σTCr.R).lookup gTCr = _
  rw [Finmap.lookup_union_right (by simp [σZ, Finmap.mem_singleton]; decide)]
  exact RTCr_lookup

theorem RCr_inv {p : Int} {n : Nat} (h : σCr.R.lookup p = some n) : (p = p0Z ∧ n = 2) ∨ (p = gTCr ∧ n = 256) := by
  have e : σCr.R.lookup p = (σZ.R ∪ σTCr.R).lookup p := rfl
  by_cases hm : p ∈ σZ.R
  · rw [e, Finmap.lookup_union_left hm] at h
    exact Or.inl (RZ_inv h)
  · rw [e, Finmap.lookup_union_right hm] at h
    exact Or.inr (RTCr_inv h)

theorem HCr_lookup (a : Int) : σCr.H.lookup a =
    if Store.InRegion a p0Z 2 then some (fnZ a) else if Store.InRegion a gTCr 256 then some (fgCr a) else none := by
  show (σZ.H ∪ σTCr.H).lookup a = _
  by_cases hm : a ∈ σZ.H
  · have hin := (memZSc_iff a).1 hm
    rw [Finmap.lookup_union_left hm, HZ_lookup, if_pos hin, if_pos hin]
  · have hin : ¬ Store.InRegion a p0Z 2 := fun hc => hm ((memZSc_iff a).2 hc)
    rw [Finmap.lookup_union_right hm, HTCr_lookup, if_neg hin]

theorem wfCr : σCr.WF where
  pos := fun p n h => by
    rcases RCr_inv h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  disj := fun p q n m hp hq hne a ha hb => by
    rcases RCr_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases RCr_inv hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact apartZT a ha hb
    · exact apartZT a hb ha
    · exact hne rfl
  domH := fun a => by
    rw [Finmap.mem_iff, HCr_lookup]
    constructor
    · rintro ⟨b, hb⟩
      by_cases h1 : Store.InRegion a p0Z 2
      · exact ⟨p0Z, 2, RCr_p0, h1⟩
      · by_cases h2 : Store.InRegion a gTCr 256
        · exact ⟨gTCr, 256, RCr_gT, h2⟩
        · simp [h1, h2] at hb
    · rintro ⟨p, n, hp, hin⟩
      rcases RCr_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fnZ a, by simp [hin]⟩
      · have h1 : ¬ Store.InRegion a p0Z 2 := fun hc => apartZT a hc hin
        exact ⟨fgCr a, by simp [h1, hin]⟩

theorem plCr : Placed σCr := fun p n h => by
  rcases RCr_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every table value is in range (a bounded fact over the 256 entries). -/
theorem tblInR : ∀ j, j < 256 → inRange (tl_crc32_cv_crc_table_init.getD j 0) = true := by decide +kernel

theorem clCr : CellsInR σCr := fun a v h => by
  rw [HCr_lookup] at h
  by_cases h1 : Store.InRegion a p0Z 2
  · rw [if_pos h1] at h
    obtain rfl := Option.some.inj h
    unfold fnZ
    split <;> decide
  · rw [if_neg h1] at h
    by_cases h2 : Store.InRegion a gTCr 256
    · rw [if_pos h2] at h
      obtain rfl := Option.some.inj h
      simp only [Store.InRegion] at h2
      exact tblInR _ (by omega)
    · rw [if_neg h2] at h
      cases h

theorem uCr : σCr ⊎ Store.empty = σCr := by
  simp only [Store.union, Store.empty, Finmap.union_empty]

theorem dCr : Store.Disj σCr Store.empty :=
  ⟨fun _ _ h => Finmap.notMem_empty h, fun _ _ h => Finmap.notMem_empty h⟩

theorem wfCru : Store.WF (σCr ⊎ Store.empty) := by rw [uCr]; exact wfCr
theorem plCru : Placed (σCr ⊎ Store.empty) := by rw [uCr]; exact plCr
theorem clCru : CellsInR (σCr ⊎ Store.empty) := by rw [uCr]; exact clCr
theorem hgCr : (σCr ⊎ Store.empty).R.lookup gTCr = some 256 := by rw [uCr]; exact RCr_gT
theorem hbCr : (σCr ⊎ Store.empty).R.lookup p0Z = some 2 := by rw [uCr]; exact RCr_p0

/-- The buffer ∗ the table, in the statement's order (buffer first). -/
theorem regionCr : (RegionAt p0Z 2 fnZ ∗ RegionAt gTCr 256 fgCr) σCr := ⟨σZ, σTCr, dZT, rfl, regionZ, regionTCr⟩

theorem hinitCr : ∀ j : Nat, j < 256 → fgCr (gTCr + j) = tl_crc32_cv_crc_table_init.getD j 0 := fun j _ => by
  have e : (gTCr + (j : Int) - gTCr).toNat = j := by omega
  simp only [fgCr, e]

theorem hcrcCr : inRange 0 = true := by decide
theorem hlenRCr : inRange 2 = true := by decide
theorem hlenCr : (BitVec.ofInt 64 2).toNat ≤ 2 := by decide

/-! ### the layout: laySc's numbers, live = σCr's 258 cells -/

def layCr : S3.Lay3 where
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
  live := VIRBridge.Live (σCr ⊎ Store.empty) scaleLay

theorem layCr_vals : layCr.envLo.toNat = 0x10000000 ∧ layCr.envTop.toNat = 0x10010000 ∧ layCr.stkLo.toNat = 0x20000000 ∧
    layCr.rsp0.toNat = 0x20010000 ∧ layCr.buf.toNat = 0x30000000 ∧ layCr.bufN = 64 ∧ layCr.cb.toNat = 0x40000000 := by
  decide

theorem liveCr_eq {c : W} (h : layCr.live c) :
    (∃ i, i < 2 ∧ c = VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) ∨
      (∃ i, i < 256 ∧ c = VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)) := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rw [uCr] at hp
  rcases RCr_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

theorem cellT_toNat : ∀ i, i < 256 → (VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)).toNat = 0x70000000 + 8 * i := by
  decide +kernel

theorem liveCr_cases {c : W} (h : layCr.live c) :
    (0x60000000 ≤ c.toNat ∧ c.toNat + 8 ≤ 0x60000010) ∨ (0x70000000 ≤ c.toNat ∧ c.toNat + 8 ≤ 0x70000800) := by
  rcases liveCr_eq h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have := cellS_toNat i hi
    omega
  · have := cellT_toNat i hi
    omega

theorem layCr_ok : layCr.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layCr_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layCr_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layCr_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨e1, e2, -, -, -, -, -⟩ := layCr_vals
    have hc' := liveCr_cases hc
    have := region_toNat (by omega) hr
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layCr_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layCr_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨-, -, e3, e4, -, -, -⟩ := layCr_vals
    have hc' := liveCr_cases hc
    have := region_toNat (by omega) hr
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layCr_vals
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, e5, e6, -⟩ := layCr_vals
    have hc' := liveCr_cases hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  cb_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, -, -, e7⟩ := layCr_vals
    have hc' := liveCr_cases hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok wfCru plCru clCru).1

/-! ### the machine at crc32's call -/

/-- k cells from b, cell j written with the table's VALUE j (not a store lookup: bf-575 spent 17 min and ~22 GB evaluating the
258-entry map per cell when the cells carried `scaleMem σCr`). -/
def wrTblCr (b : W) (m : X86.Mem) : Nat → X86.Mem
  | 0 => m
  | k + 1 => (wrTblCr b m k).writeN (VIRC.cellAddr b (BitVec.ofNat 64 k))
      (BitVec.ofInt 64 (tl_crc32_cv_crc_table_init.getD k 0)) 8

/-- The driver's three words (memSc0), the buffer's 2 cells and the table's 256, then the arguments, the table first. -/
def memCr : X86.Mem :=
  ((((wrTblCr (scaleLay gTCr) (wrCellsSc σCr (scaleLay p0Z) memSc0 2) 256)
    |>.writeN layCr.env0 (scaleLay gTCr) 8)
    |>.writeN (layCr.env0 + 8) (BitVec.ofNat 64 255) 8)
    |>.writeN (layCr.env0 + 16) (scaleLay p0Z) 8)
    |>.writeN (layCr.env0 + 24) (BitVec.ofNat 64 2) 8

def cpuCr : X86.Cpu :=
  { regs := { r14 := layCr.buf, rbx := layCr.cb, r12 := layCr.env0, rsp := layCr.rsp0 }, rip := base0, mem := memCr }

theorem repCr_S : ∀ i, i < 2 → cpuCr.mem.readN (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σCr ⊎ Store.empty) (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The memory side of the table's read-back: no store map in it. -/
theorem memTCr : ∀ i, i < 256 → cpuCr.mem.readN (VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)) 8 =
    BitVec.ofInt 64 (tl_crc32_cv_crc_table_init.getD i 0) := by
  decide +kernel

/-- The store side, generically: the table cell i holds the table's entry i. -/
theorem storeTCr : ∀ i, i < 256 → scaleMem (σCr ⊎ Store.empty) (VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)) =
    BitVec.ofInt 64 (tl_crc32_cv_crc_table_init.getD i 0) := by
  intro i hi
  have hc := cellT_toNat i hi
  have hk : (VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)).toNat / 8 = 0x0E000000 + i := by omega
  have h1 : ¬ Store.InRegion (((0x0E000000 + i : Nat)) : Int) p0Z 2 := by
    simp only [Store.InRegion, p0Z]; omega
  have h2 : Store.InRegion (((0x0E000000 + i : Nat)) : Int) gTCr 256 := by
    simp only [Store.InRegion, gTCr]; omega
  have hf : fgCr (((0x0E000000 + i : Nat)) : Int) = tl_crc32_cv_crc_table_init.getD i 0 := by
    have e : ((((0x0E000000 + i : Nat)) : Int) - gTCr).toNat = i := by simp only [gTCr]; omega
    simp only [fgCr, e]
  show BitVec.ofInt 64 (((σCr ⊎ Store.empty).H.lookup
    (((VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)).toNat / 8 : Nat) : Int)).getD 0) = _
  rw [hk, uCr, HCr_lookup, if_neg h1, if_pos h2, Option.getD_some, hf]

theorem repCr_T : ∀ i, i < 256 → cpuCr.mem.readN (VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σCr ⊎ Store.empty) (VIRC.cellAddr (scaleLay gTCr) (BitVec.ofNat 64 i)) := fun i hi =>
  (memTCr i hi).trans (storeTCr i hi).symm

theorem driverCall_cr :
    S3.DriverCall layCr [scaleLay gTCr, BitVec.ofNat 64 256, scaleLay p0Z, BitVec.ofNat 64 2] (scaleMem (σCr ⊎ Store.empty))
      cpuCr where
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
    rcases liveCr_eq h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact repCr_S i hi
    · exact repCr_T i hi
  words := by
    intro j hj
    match j, hj with
    | 0, _ => simp only [List.getElem_cons_zero]; decide +kernel
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 2, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | 3, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by decide
  stk := by decide

theorem hliveCr : ∀ a, VIRBridge.Live (σCr ⊎ Store.empty) scaleLay a → layCr.live a := fun _ h => h
theorem retcCr : X86.canonical layCr.ret0 = true := by decide

/-! ### the code facts for eTy 0 2 at ilen15 and base0 -/

def CCr : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1 base0
def PCr : X86.Program := S3.lower3u ilen15 (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesCr_eq : S3.bytes CCr (S3.allCode CCr (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1) = 241175 := by
  decide +kernel

theorem bytesCr_lt : S3.bytes CCr (S3.allCode CCr (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1) < 2 ^ 40 := by
  rw [bytesCr_eq]; decide

theorem hbytesCr : S3.bytes CCr (S3.allCode CCr (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesCr_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainCr : S3.needW (lower2T Γc (eTy 0 2) []).1 ≤ layCr.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblCr : ∀ x ∈ (lower2T Γc (eTy 0 2) []).2, S3.needW x.2 ≤ layCr.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubCr : layCr.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CCr (S3.stubHead CCr)) := by decide +kernel

theorem hcanonCr : ∀ x i, PCr.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CCr base0 (S3.allCode CCr (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesCr_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### the source run's finish by evaluation -/

def cCr : Config := (instL 0 [.const (.cap gTCr), .const (.cap p0Z)] (eTy 0 2), σCr ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NCr : Nat := 1000

def aCr : Atom₂ := match (run₂ NCr cCr).1 with
  | .ret a => a
  | _ => .var 0

def wCr : Atom₂ := (Atom.eval aCr).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rCr_eq : run₂ NCr cCr = (.ret aCr, (run₂ NCr cCr).2) := rfl

theorem stepsCr : Steps₂ cCr (.ret aCr, (run₂ NCr cCr).2) := by
  have h := run₂_steps NCr cCr
  rw [rCr_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evCr : Atom.eval aCr = some wCr := rfl

/-! ### the two theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/

example := crc32_x86 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
  hgCr hbCr (ilen := ilen15) (base := base0) (C := CCr) (p := PCr) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
  hbytesCr needMainCr needTblCr layCr_ok hcanonCr retcCr stubCr (s := cpuCr) driverCall_cr rfl hliveCr aCr (run₂ NCr cCr).2
  wCr stepsCr evCr

example := crc32_x86_of_gen 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru
  clCru hgCr hbCr (ilen := ilen15) (base := base0) (C := CCr) (p := PCr) (L := layCr) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesCr needMainCr needTblCr layCr_ok hcanonCr retcCr stubCr (s := cpuCr) driverCall_cr rfl
  hliveCr aCr (run₂ NCr cCr).2 wCr stepsCr evCr

/-- **crc32_x86_closedCr.** `crc32_x86` at crc = 0, len = 2 on "a" and the CRC table, at the source run's finish. -/
def crc32_x86_closedCr :=
  crc32_x86 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
    hgCr hbCr (ilen := ilen15) (base := base0) (C := CCr) (p := PCr) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesCr needMainCr needTblCr layCr_ok hcanonCr retcCr stubCr (s := cpuCr) driverCall_cr rfl hliveCr aCr
    (run₂ NCr cCr).2 wCr stepsCr evCr

/-! ### the main side: the word run from its start state has no reason to return RES -/

def s0Cr : WSt × WMem := (.run (lower2T Γc (eTy 0 2) []).1
  [scaleLay gTCr, BitVec.ofNat 64 256, scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σCr ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okCr : okRun layCr (lower2T Γc (eTy 0 2) []).2 2000 s0Cr = true := by decide +kernel

/-- **crc32_x86_mainCr.** The main side: crc32_z's x86 run reaches `done`, with words VRel-related to the CRC-32 value. -/
def crc32_x86_mainCr := left_of_noRes crc32_x86_closedCr (okRun_sound okCr)

end Brownfield.S2BX

#check @Brownfield.S2BX.crc32_x86_mainCr
#print axioms Brownfield.S2BX.lookup_insTCr
#print axioms Brownfield.S2BX.regionCr
#print axioms Brownfield.S2BX.clCr
#print axioms Brownfield.S2BX.layCr_ok
#print axioms Brownfield.S2BX.driverCall_cr
#print axioms Brownfield.S2BX.bytesCr_eq
#print axioms Brownfield.S2BX.okCr
#print axioms Brownfield.S2BX.crc32_x86_closedCr
#print axioms Brownfield.S2BX.crc32_x86_mainCr
