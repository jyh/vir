-- MUTANT (row 744, GS4 red 1): X86WitSf with the buffer length argument word written as 15
/-
  STATUS-vir row 744 (PREDICTIONS-HARDENED-GS-1): a CLOSED witness of `sumcopy_x86` (row 596), sum_copy through the x86 edge,
  at n = 2 on the src "a" (X86WitZv's σZ: bytes 97, 0 at p0Z = 0x0C000000, L = 2) with a 16-cell zero buffer at pbSc =
  0x0D000000 (the caller's frame region). Every premise is discharged by a closed term:
  - W1 the buffer σBSc, the store σSc = σZ ⊎ σBSc and its facts, and the source facts at n = 2 (`hfSc`: every value of fnZ is
    a byte);
  - W2 `laySc`: X86WitEv's placement with four argument words (env0 = envTop − 32), a 64-word buffer, and live = σSc's 18
    cells; the buffer's 16 cells are closed by bounded `∀ i < 16` facts the kernel decides (measured bf-554);
  - W3 `cpuSc` and `driverCall_sc`: the driver's three words, the 18 cells (`wrCellsSc`), the arguments
    [scaleLay pbSc, 16, scaleLay p0Z, 2] at env0;
  - W4 the code facts for eTyF 2 at ilen15 and base0;
  - W5 the `example` applying `sumcopy_x86` at every closed argument, and `sumcopy_x86_closedSc` at the source run's own
    finish (`run₂`), so nothing is left;
  - W6 the main side: the word run from its start state walked with fuel 2000 (`okSc`), so the resource disjunct is refuted.
  The red is attempts/X86WitSfMutW.lean (the buffer's length argument word written as 15). X86WitSfj.lean is GENERATED from
  W4–W6 by tools/mk_sumcopy_wit_j.py.
-/
import Brownfield.S2B.X86WitZv
import Brownfield.S2B.X86Sf
import Brownfield.S2B.WRunOk

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-! ### W1: the buffer region, the store, the source facts at n = 2 -/

def pbSc : Int := 0x0D000000
def gSc : Int → Int := fun _ => 0

def σBSc : Store := ⟨Store.fill ∅ pbSc 0 16, Finmap.singleton (β := fun _ : Int => Nat) pbSc 16⟩
def σSc : Store := σZ ⊎ σBSc

theorem RBSc_lookup : σBSc.R.lookup pbSc = some 16 := Finmap.lookup_singleton_eq

theorem RBSc_inv {p : Int} {n : Nat} (h : σBSc.R.lookup p = some n) : p = pbSc ∧ n = 16 := by
  by_cases hp : p = pbSc
  · subst hp; rw [RBSc_lookup] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · have : σBSc.R.lookup p = none := Finmap.lookup_eq_none.mpr (by simp [σBSc, Finmap.mem_singleton, hp])
    rw [this] at h; cases h

theorem HBSc_lookup (a : Int) : σBSc.H.lookup a = if Store.InRegion a pbSc 16 then some (gSc a) else none := by
  show (Store.fill ∅ pbSc 0 16).lookup a = _
  rw [Store.lookup_fill]
  simp [Store.InRegion, gSc]

theorem regionBSc : RegionAt pbSc 16 gSc σBSc := ⟨rfl, HBSc_lookup⟩

theorem memZSc_iff (a : Int) : a ∈ σZ.H ↔ Store.InRegion a p0Z 2 := by
  rw [Finmap.mem_iff, HZ_lookup]
  by_cases hc : Store.InRegion a p0Z 2
  · simp [hc]
  · simp [hc]

theorem memBSc_iff (a : Int) : a ∈ σBSc.H ↔ Store.InRegion a pbSc 16 := by
  rw [Finmap.mem_iff, HBSc_lookup]
  by_cases hc : Store.InRegion a pbSc 16
  · simp [hc]
  · simp [hc]

theorem apartZSc (a : Int) (h1 : Store.InRegion a p0Z 2) (h2 : Store.InRegion a pbSc 16) : False := by
  simp only [Store.InRegion, p0Z, pbSc] at h1 h2
  omega

theorem dZSc : Store.Disj σZ σBSc := by
  refine ⟨fun a h1 h2 => apartZSc a ((memZSc_iff a).1 h1) ((memBSc_iff a).1 h2), fun p h1 h2 => ?_⟩
  have e1 : p = p0Z := by simpa [σZ, Finmap.mem_singleton] using h1
  have e2 : p = pbSc := by simpa [σBSc, Finmap.mem_singleton] using h2
  rw [e1] at e2
  exact absurd e2 (by decide)

theorem RSc_p0 : σSc.R.lookup p0Z = some 2 := by
  show (σZ.R ∪ σBSc.R).lookup p0Z = _
  rw [Finmap.lookup_union_left (by simp [σZ, Finmap.mem_singleton])]
  exact RZ_lookup

theorem RSc_pb : σSc.R.lookup pbSc = some 16 := by
  show (σZ.R ∪ σBSc.R).lookup pbSc = _
  rw [Finmap.lookup_union_right (by simp [σZ, Finmap.mem_singleton]; decide)]
  exact RBSc_lookup

theorem RSc_inv {p : Int} {n : Nat} (h : σSc.R.lookup p = some n) : (p = p0Z ∧ n = 2) ∨ (p = pbSc ∧ n = 16) := by
  have e : σSc.R.lookup p = (σZ.R ∪ σBSc.R).lookup p := rfl
  by_cases hm : p ∈ σZ.R
  · rw [e, Finmap.lookup_union_left hm] at h
    exact Or.inl (RZ_inv h)
  · rw [e, Finmap.lookup_union_right hm] at h
    exact Or.inr (RBSc_inv h)

theorem HSc_lookup (a : Int) : σSc.H.lookup a =
    if Store.InRegion a p0Z 2 then some (fnZ a) else if Store.InRegion a pbSc 16 then some (gSc a) else none := by
  show (σZ.H ∪ σBSc.H).lookup a = _
  by_cases hm : a ∈ σZ.H
  · have hin := (memZSc_iff a).1 hm
    rw [Finmap.lookup_union_left hm, HZ_lookup, if_pos hin, if_pos hin]
  · have hin : ¬ Store.InRegion a p0Z 2 := fun hc => hm ((memZSc_iff a).2 hc)
    rw [Finmap.lookup_union_right hm, HBSc_lookup, if_neg hin]

theorem wfSc : σSc.WF where
  pos := fun p n h => by
    rcases RSc_inv h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  disj := fun p q n m hp hq hne a ha hb => by
    rcases RSc_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases RSc_inv hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact apartZSc a ha hb
    · exact apartZSc a hb ha
    · exact hne rfl
  domH := fun a => by
    rw [Finmap.mem_iff, HSc_lookup]
    constructor
    · rintro ⟨b, hb⟩
      by_cases h1 : Store.InRegion a p0Z 2
      · exact ⟨p0Z, 2, RSc_p0, h1⟩
      · by_cases h2 : Store.InRegion a pbSc 16
        · exact ⟨pbSc, 16, RSc_pb, h2⟩
        · simp [h1, h2] at hb
    · rintro ⟨p, n, hp, hin⟩
      rcases RSc_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fnZ a, by simp [hin]⟩
      · have h1 : ¬ Store.InRegion a p0Z 2 := fun hc => apartZSc a hc hin
        exact ⟨gSc a, by simp [h1, hin]⟩

theorem plSc : Placed σSc := fun p n h => by
  rcases RSc_inv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem clSc : CellsInR σSc := fun a v h => by
  rw [HSc_lookup] at h
  by_cases h1 : Store.InRegion a p0Z 2
  · rw [if_pos h1] at h
    obtain rfl := Option.some.inj h
    unfold fnZ
    split <;> decide
  · rw [if_neg h1] at h
    by_cases h2 : Store.InRegion a pbSc 16
    · rw [if_pos h2] at h
      obtain rfl := Option.some.inj h
      simp only [gSc]
      decide
    · rw [if_neg h2] at h
      cases h

theorem uSc : σSc ⊎ Store.empty = σSc := by
  simp only [Store.union, Store.empty, Finmap.union_empty]

theorem dSc : Store.Disj σSc Store.empty :=
  ⟨fun _ _ h => Finmap.notMem_empty h, fun _ _ h => Finmap.notMem_empty h⟩

theorem wfScu : Store.WF (σSc ⊎ Store.empty) := by rw [uSc]; exact wfSc
theorem plScu : Placed (σSc ⊎ Store.empty) := by rw [uSc]; exact plSc
theorem clScu : CellsInR (σSc ⊎ Store.empty) := by rw [uSc]; exact clSc
theorem hbRSc : (σSc ⊎ Store.empty).R.lookup pbSc = some 16 := by rw [uSc]; exact RSc_pb
theorem hsRSc : (σSc ⊎ Store.empty).R.lookup p0Z = some 2 := by rw [uSc]; exact RSc_p0

/-- The src ∗ the buffer, in the statement's order (src first). -/
theorem regionSc : (RegionAt p0Z 2 fnZ ∗ RegionAt pbSc 16 gSc) σSc := ⟨σZ, σBSc, dZSc, rfl, regionZ, regionBSc⟩

theorem hn1Sc : (-2147483648 : Int) ≤ 2 := by decide
theorem hn2Sc : (2 : Int) < 2147483648 := by decide
theorem hLSc : min (2 : Int) 16 ≤ ((2 : Nat) : Int) := by decide
theorem hfSc : ∀ j, 0 ≤ fnZ j ∧ fnZ j ≤ 255 := fun j => by
  by_cases h : j = p0Z <;> simp [fnZ, h]

/-! ### W2: the layout, its live set the store's own 18 cells -/

def laySc : S3.Lay3 where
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
  live := VIRBridge.Live (σSc ⊎ Store.empty) scaleLay

theorem laySc_vals : laySc.envLo.toNat = 0x10000000 ∧ laySc.envTop.toNat = 0x10010000 ∧ laySc.stkLo.toNat = 0x20000000 ∧
    laySc.rsp0.toNat = 0x20010000 ∧ laySc.buf.toNat = 0x30000000 ∧ laySc.bufN = 64 ∧ laySc.cb.toNat = 0x40000000 := by
  decide

/-- A live cell is one of the src's 2 or the buffer's 16. -/
theorem liveSc_eq {c : W} (h : laySc.live c) :
    (∃ i, i < 2 ∧ c = VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) ∨
      (∃ i, i < 16 ∧ c = VIRC.cellAddr (scaleLay pbSc) (BitVec.ofNat 64 i)) := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rw [uSc] at hp
  rcases RSc_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

theorem cellS_toNat : ∀ i, i < 2 → (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)).toNat = 0x60000000 + 8 * i := by
  decide +kernel

theorem cellB_toNat : ∀ i, i < 16 → (VIRC.cellAddr (scaleLay pbSc) (BitVec.ofNat 64 i)).toNat = 0x68000000 + 8 * i := by
  decide +kernel

theorem liveSc_cases {c : W} (h : laySc.live c) :
    (0x60000000 ≤ c.toNat ∧ c.toNat + 8 ≤ 0x60000010) ∨ (0x68000000 ≤ c.toNat ∧ c.toNat + 8 ≤ 0x68000080) := by
  rcases liveSc_eq h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have := cellS_toNat i hi
    omega
  · have := cellB_toNat i hi
    omega

theorem laySc_ok : laySc.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := laySc_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := laySc_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := laySc_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨e1, e2, -, -, -, -, -⟩ := laySc_vals
    have hc' := liveSc_cases hc
    have := region_toNat (by omega) hr
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := laySc_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := laySc_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨-, -, e3, e4, -, -, -⟩ := laySc_vals
    have hc' := liveSc_cases hc
    have := region_toNat (by omega) hr
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := laySc_vals
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, e5, e6, -⟩ := laySc_vals
    have hc' := liveSc_cases hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  cb_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, -, -, e7⟩ := laySc_vals
    have hc' := liveSc_cases hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok wfScu plScu clScu).1

/-! ### W3: the machine at the driver's call -/

/-- k cells from b, each written with the store's own word at its address (the cells as the driver lays them out). -/
def wrCellsSc (σ : Store) (b : W) (m : X86.Mem) : Nat → X86.Mem
  | 0 => m
  | k + 1 => (wrCellsSc σ b m k).writeN (VIRC.cellAddr b (BitVec.ofNat 64 k))
      (scaleMem σ (VIRC.cellAddr b (BitVec.ofNat 64 k))) 8

/-- The driver's three words (row 521's `memU`). -/
def memSc0 : X86.Mem :=
  ((X86.Mem.empty.writeN laySc.rsp0 laySc.ret0 8).writeN (laySc.cb + 16) laySc.envLo 8).writeN (laySc.cb + 24) laySc.stkLo 8

/-- … then the src's 2 cells and the buffer's 16, then the four argument words at env0. -/
def memSc : X86.Mem :=
  ((((wrCellsSc σSc (scaleLay pbSc) (wrCellsSc σSc (scaleLay p0Z) memSc0 2) 16)
    |>.writeN laySc.env0 (scaleLay pbSc) 8)
    |>.writeN (laySc.env0 + 8) (BitVec.ofNat 64 15) 8)
    |>.writeN (laySc.env0 + 16) (scaleLay p0Z) 8)
    |>.writeN (laySc.env0 + 24) (BitVec.ofNat 64 2) 8

def cpuSc : X86.Cpu :=
  { regs := { r14 := laySc.buf, rbx := laySc.cb, r12 := laySc.env0, rsp := laySc.rsp0 }, rip := base0, mem := memSc }

theorem repS : ∀ i, i < 2 → cpuSc.mem.readN (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σSc ⊎ Store.empty) (VIRC.cellAddr (scaleLay p0Z) (BitVec.ofNat 64 i)) := by
  decide +kernel

theorem repB : ∀ i, i < 16 → cpuSc.mem.readN (VIRC.cellAddr (scaleLay pbSc) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σSc ⊎ Store.empty) (VIRC.cellAddr (scaleLay pbSc) (BitVec.ofNat 64 i)) := by
  decide +kernel

theorem driverCall_sc :
    S3.DriverCall laySc [scaleLay pbSc, BitVec.ofNat 64 16, scaleLay p0Z, BitVec.ofNat 64 2] (scaleMem (σSc ⊎ Store.empty))
      cpuSc where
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
    rcases liveSc_eq h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact repS i hi
    · exact repB i hi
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

theorem hliveSc : ∀ a, VIRBridge.Live (σSc ⊎ Store.empty) scaleLay a → laySc.live a := fun _ h => h
theorem retcSc : X86.canonical laySc.ret0 = true := by decide

/-! ### W4: the code facts for eTyF 2 at ilen15 and base0 -/

def CSc : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1 base0
def PSc : X86.Program := S3.lower3u ilen15 (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesSc_lt : S3.bytes CSc (S3.allCode CSc (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1) < 2 ^ 40 := by
  decide +kernel

theorem hbytesSc : S3.bytes CSc (S3.allCode CSc (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesSc_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainSc : S3.needW (lower2T Γf (eTyF 2) []).1 ≤ laySc.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblSc : ∀ x ∈ (lower2T Γf (eTyF 2) []).2, S3.needW x.2 ≤ laySc.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubSc : laySc.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CSc (S3.stubHead CSc)) := by decide

theorem hcanonSc : ∀ x i, PSc.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CSc base0 (S3.allCode CSc (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesSc_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### W5: the source run's finish by evaluation; the theorem at every closed argument -/

def cSc : Config := (instL 0 [.const (.cap pbSc), .const (.cap p0Z)] (eTyF 2), σSc ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step (bf-553 measured the return step). -/
def NSc : Nat := 1000

def aSc : Atom₂ := match (run₂ NSc cSc).1 with
  | .ret a => a
  | _ => .var 0

def wSc : Atom₂ := (Atom.eval aSc).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rSc_eq : run₂ NSc cSc = (.ret aSc, (run₂ NSc cSc).2) := rfl

theorem stepsSc : Steps₂ cSc (.ret aSc, (run₂ NSc cSc).2) := by
  have h := run₂_steps NSc cSc
  rw [rSc_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evSc : Atom.eval aSc = some wSc := rfl

/-- The ground (harness/headline_apps.py reads a library `example` that applies a listed theorem): `sumcopy_x86` itself at
every closed argument. -/
example := sumcopy_x86 pbSc p0Z 2 2 fnZ gSc hn1Sc hn2Sc hLSc hfSc σSc Store.empty regionSc dSc wfScu plScu clScu hbRSc hsRSc
  (ilen := ilen15) (base := base0) (C := CSc) (pr := PSc) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesSc
  needMainSc needTblSc laySc_ok hcanonSc retcSc stubSc (cpu := cpuSc) driverCall_sc rfl hliveSc aSc (run₂ NSc cSc).2 wSc
  stepsSc evSc

/-- **sumcopy_x86_closedSc.** `sumcopy_x86` at n = 2 on "a" and the zero buffer, at the source run's own finish: no
hypothesis. -/
def sumcopy_x86_closedSc :=
  sumcopy_x86 pbSc p0Z 2 2 fnZ gSc hn1Sc hn2Sc hLSc hfSc σSc Store.empty regionSc dSc wfScu plScu clScu hbRSc hsRSc
    (ilen := ilen15) (base := base0) (C := CSc) (pr := PSc) (Ly := laySc) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesSc
    needMainSc needTblSc laySc_ok hcanonSc retcSc stubSc (cpu := cpuSc) driverCall_sc rfl hliveSc aSc (run₂ NSc cSc).2 wSc
    stepsSc evSc

/-! ### W6: the main side; the word run from its start state has no reason to return RES -/

/-- The start state of the word run, as `sumcopy_x86_closedSc`'s statement names it. -/
def s0Sc : WSt × WMem := (.run (lower2T Γf (eTyF 2) []).1
  [scaleLay pbSc, BitVec.ofNat 64 16, scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σSc ⊎ Store.empty))

set_option maxRecDepth 200000 in
theorem okSc : okRun laySc (lower2T Γf (eTyF 2) []).2 2000 s0Sc = true := by decide +kernel

/-- **sumcopy_x86_mainSc.** The main side: sum_copy's x86 run reaches `done`, with words VRel-related to the sum. -/
def sumcopy_x86_mainSc := left_of_noRes sumcopy_x86_closedSc (okRun_sound okSc)

end Brownfield.S2BX

#check @Brownfield.S2BX.sumcopy_x86_mainSc
#print axioms Brownfield.S2BX.regionSc
#print axioms Brownfield.S2BX.laySc_ok
#print axioms Brownfield.S2BX.driverCall_sc
#print axioms Brownfield.S2BX.okSc
#print axioms Brownfield.S2BX.sumcopy_x86_closedSc
#print axioms Brownfield.S2BX.sumcopy_x86_mainSc
