/-
  STATUS-vir row 725 (PREDICTIONS-CARES-SIZE-X86-WIT WZ1–WZ5): a CLOSED witness of `cares_size_x86_value`, c-ares 1.12.0's size
  function through x86, at the name "a" (bytes 97, 0) placed at p0 = 0x0C000000. Every premise is discharged by a closed term:
  - W1 the store `σZ` (one region, the name) with the empty frame, and the source facts;
  - W2 `layZ`: row 521's placement with two argument words and `live` = the store's own live cells (so `hlive` is the identity
    and `live_sep` is `sep_of_layout`); `layZ_ok`, its 18 fields;
  - W3 `cpuZ` and `driverCall_z`: the driver's words, the region's two words at their scaled addresses, and the arguments
    [scaleLay p0, 2] at env0;
  - W4 the code facts for `eTyZ` at ilen15 and base0 (input-independent);
  - W5 `cares_size_x86_runZ`: the theorem at all of it (only the finishing run and `Atom.eval` left);
  - W6 `cares_size_x86_closedZ`: the run by `run₂` and `run₂_steps`, no hypothesis left; and the `example` that applies
    `cares_size_x86_value` itself at every closed argument.
  The red is attempts/X86WitZvMutW.lean (the length argument word written as 3).
-/
import Brownfield.S2B.X86Zv
import Brownfield.X86Concrete

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)

/-! ### W1: the name "a" at p0, its store, the source facts -/

def p0Z : Int := 0x0C000000

/-- The name's bytes: 97 ('a') at p0, 0 elsewhere (the terminator at p0 + 1). -/
def fnZ (a : Int) : Int := if a = p0Z then 97 else 0

def σZ : Store := ⟨Finmap.insert (p0Z + 1) 0 (Finmap.singleton (β := fun _ : Int => Int) p0Z 97),
  Finmap.singleton (β := fun _ : Int => Nat) p0Z 2⟩

theorem uZ : σZ ⊎ Store.empty = σZ := by
  simp only [Store.union, Store.empty, Finmap.union_empty]

theorem RZ_lookup : σZ.R.lookup p0Z = some 2 := Finmap.lookup_singleton_eq

theorem RZ_inv {p : Int} {n : Nat} (h : σZ.R.lookup p = some n) : p = p0Z ∧ n = 2 := by
  by_cases hp : p = p0Z
  · subst hp; rw [RZ_lookup] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · have : σZ.R.lookup p = none := Finmap.lookup_eq_none.mpr (by simp [σZ, Finmap.mem_singleton, hp])
    rw [this] at h; cases h

theorem HZ_lookup (a : Int) : σZ.H.lookup a = if Store.InRegion a p0Z 2 then some (fnZ a) else none := by
  show (Finmap.insert (p0Z + 1) 0 (Finmap.singleton (β := fun _ : Int => Int) p0Z 97)).lookup a = _
  by_cases h1 : a = p0Z + 1
  · subst h1; rw [Finmap.lookup_insert]; simp [Store.InRegion, fnZ, p0Z]
  · rw [Finmap.lookup_insert_of_ne _ h1]
    by_cases h0 : a = p0Z
    · subst h0; rw [Finmap.lookup_singleton_eq]; simp [Store.InRegion, fnZ]
    · rw [Finmap.lookup_eq_none.mpr (by simp [Finmap.mem_singleton, h0])]
      have : ¬ Store.InRegion a p0Z 2 := by simp only [Store.InRegion]; omega
      simp [this]

theorem regionZ : RegionAt p0Z 2 fnZ σZ := ⟨rfl, HZ_lookup⟩

theorem wfZ : σZ.WF where
  pos := fun p n h => by obtain ⟨-, rfl⟩ := RZ_inv h; decide
  disj := fun p q n m hp hq hne => by
    obtain ⟨rfl, -⟩ := RZ_inv hp; obtain ⟨rfl, -⟩ := RZ_inv hq; exact absurd rfl hne
  domH := fun a => by
    rw [Finmap.mem_iff, HZ_lookup]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨p0Z, 2, RZ_lookup, ?_⟩
      by_contra hc
      simp [hc] at hb
    · rintro ⟨p, n, hp, hin⟩
      obtain ⟨rfl, rfl⟩ := RZ_inv hp
      exact ⟨fnZ a, by simp [hin]⟩

theorem plZ : Placed σZ := fun p n h => by
  obtain ⟨rfl, rfl⟩ := RZ_inv h
  decide

theorem clZ : CellsInR σZ := fun a v h => by
  rw [HZ_lookup] at h
  by_cases hin : Store.InRegion a p0Z 2
  · rw [if_pos hin] at h
    obtain rfl := Option.some.inj h
    unfold fnZ
    split <;> decide
  · rw [if_neg hin] at h
    cases h

theorem dZ : Store.Disj σZ Store.empty :=
  ⟨fun _ _ h => Finmap.notMem_empty h, fun _ _ h => Finmap.notMem_empty h⟩

theorem wfZu : Store.WF (σZ ⊎ Store.empty) := by rw [uZ]; exact wfZ
theorem plZu : Placed (σZ ⊎ Store.empty) := by rw [uZ]; exact plZ
theorem clZu : CellsInR (σZ ⊎ Store.empty) := by rw [uZ]; exact clZ
theorem hnRZ : (σZ ⊎ Store.empty).R.lookup p0Z = some 2 := by rw [uZ]; exact RZ_lookup

theorem hz0Z : (0 : Int) ≤ 1 := by decide
theorem hzLZ : (1 : Int) < ((2 : Nat) : Int) := by decide
theorem hzeroZ : BitVec.ofInt 8 (fnZ (p0Z + 1)) = 0 := by decide
theorem hnzZ : NoZ p0Z fnZ 1 := fun j h0 h1 => by
  have hj : j = 0 := by omega
  subst hj
  decide
theorem hz63Z : (1 : Int) < 2 ^ 63 := by decide

/-! ### W2: the layout, its live set the store's own -/

/-- row 521's placement (X86Concrete's `layU`) with env0 two words below envTop (the two argument words), a 64-word buffer,
and the live set the store's own live cells. -/
def layZ : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x1000FFF0
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
  buf := 0x30000000
  bufN := 64
  cb := 0x40000000
  stubRet := 0x400023
  live := VIRBridge.Live (σZ ⊎ Store.empty) scaleLay

theorem layZ_vals : layZ.envLo.toNat = 0x10000000 ∧ layZ.envTop.toNat = 0x10010000 ∧ layZ.stkLo.toNat = 0x20000000 ∧
    layZ.rsp0.toNat = 0x20010000 ∧ layZ.buf.toNat = 0x30000000 ∧ layZ.bufN = 64 ∧ layZ.cb.toNat = 0x40000000 := by
  decide

/-- The live cells are the name's two words, at 8·p0 and 8·p0 + 8. -/
theorem liveZ_eq {c : W} (h : layZ.live c) : c = scaleLay p0Z ∨ c = scaleLay p0Z + 8 := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rw [uZ] at hp
  obtain ⟨rfl, rfl⟩ := RZ_inv hp
  match i, hi with
  | 0, _ => left; decide
  | 1, _ => right; decide
  | k + 2, h => exact absurd h (by omega)

theorem liveZ_cases {c : W} (h : layZ.live c) : c.toNat = 0x60000000 ∨ c.toNat = 0x60000008 := by
  rcases liveZ_eq h with rfl | rfl
  · left; decide
  · right; decide

theorem layZ_ok : layZ.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layZ_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layZ_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layZ_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨e1, e2, -, -, -, -, -⟩ := layZ_vals
    have hc' := liveZ_cases hc
    have := region_toNat (by omega) hr
    omega
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layZ_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layZ_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    rintro a ⟨h1a, h1b⟩ ⟨c, hc, hr⟩
    obtain ⟨-, -, e3, e4, -, -, -⟩ := layZ_vals
    have hc' := liveZ_cases hc
    have := region_toNat (by omega) hr
    omega
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layZ_vals
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, e5, e6, -⟩ := layZ_vals
    have hc' := liveZ_cases hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  cb_live := by
    rintro a h1 ⟨c, hc, hr⟩
    obtain ⟨-, -, -, -, -, -, e7⟩ := layZ_vals
    have hc' := liveZ_cases hc
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) hr
    omega
  live_sep := VIRBridge.sep_of_layout (loader_ok wfZu plZu clZu).1

/-! ### W3: the machine at the driver's call -/

/-- The driver's three words (as row 521's `memU`), the region's two words at their scaled addresses, the arguments at env0. -/
def memZ : X86.Mem :=
  ((((((X86.Mem.empty.writeN layZ.rsp0 layZ.ret0 8).writeN (layZ.cb + 16) layZ.envLo 8).writeN (layZ.cb + 24) layZ.stkLo 8)
    |>.writeN (scaleLay p0Z) (scaleMem σZ (scaleLay p0Z)) 8)
    |>.writeN (scaleLay p0Z + 8) (scaleMem σZ (scaleLay p0Z + 8)) 8)
    |>.writeN layZ.env0 (scaleLay p0Z) 8)
    |>.writeN (layZ.env0 + 8) (BitVec.ofNat 64 2) 8

def cpuZ : X86.Cpu :=
  { regs := { r14 := layZ.buf, rbx := layZ.cb, r12 := layZ.env0, rsp := layZ.rsp0 }, rip := base0, mem := memZ }

theorem driverCall_z : S3.DriverCall layZ [scaleLay p0Z, BitVec.ofNat 64 2] (scaleMem (σZ ⊎ Store.empty)) cpuZ where
  stopped := by decide
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide
  cb16 := by decide
  cb24 := by decide
  rep := by
    intro a h
    rw [uZ]
    rcases liveZ_eq h with rfl | rfl <;> decide
  words := by
    intro j hj
    match j, hj with
    | 0, _ => simp only [List.getElem_cons_zero]; decide
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
    | n + 2, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by decide
  stk := by decide

theorem hliveZ : ∀ a, VIRBridge.Live (σZ ⊎ Store.empty) scaleLay a → layZ.live a := fun _ h => h

/-! ### W4: the code facts for eTyZ at ilen15 and base0 (they do not read the input) -/

def CZ : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γz eTyZ []).2 (lower2T Γz eTyZ []).1 base0
def PZ : X86.Program := S3.lower3u ilen15 (lower2T Γz eTyZ []).2 (lower2T Γz eTyZ []).1 base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesZ_lt : S3.bytes CZ (S3.allCode CZ (lower2T Γz eTyZ []).2 (lower2T Γz eTyZ []).1) < 2 ^ 40 := by
  decide

theorem hbytesZ : S3.bytes CZ (S3.allCode CZ (lower2T Γz eTyZ []).2 (lower2T Γz eTyZ []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesZ_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainZ : S3.needW (lower2T Γz eTyZ []).1 ≤ layZ.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblZ : ∀ x ∈ (lower2T Γz eTyZ []).2, S3.needW x.2 ≤ layZ.bufN := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubZ : layZ.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CZ (S3.stubHead CZ)) := by decide

theorem hcanonZ : ∀ x i, PZ.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CZ base0 (S3.allCode CZ (lower2T Γz eTyZ []).2 (lower2T Γz eTyZ []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesZ_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

theorem retcZ : X86.canonical layZ.ret0 = true := by decide

/-! ### W5: the theorem at every x86 premise; the finishing run and `Atom.eval` are what is left -/

/-- **cares_size_x86_runZ.** `cares_size_x86_value` at the name "a", the store σZ, `layZ`, ilen15, base0 and `cpuZ`: no x86
premise is open. -/
def cares_size_x86_runZ := cares_size_x86_value p0Z 1 2 fnZ hz0Z hzLZ hzeroZ hnzZ hz63Z σZ Store.empty regionZ dZ wfZu plZu
  clZu hnRZ (ilen := ilen15) (base := base0) (C := CZ) (p := PZ) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesZ
  needMainZ needTblZ layZ_ok hcanonZ retcZ stubZ (cpu := cpuZ) driverCall_z rfl hliveZ

/-! ### W6: the finishing run by evaluation; nothing left -/

def cZ : Config := (instL 0 [.const (.cap p0Z)] eTyZ, σZ ⊎ Store.empty)

/-- A step bound, not a count: `run₂` stops at the first configuration with no step. -/
def NZ : Nat := 1000

def aZ : Atom₂ := match (run₂ NZ cZ).1 with
  | .ret a => a
  | _ => .var 0

def wZ : Atom₂ := (Atom.eval aZ).getD (.var 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rZ_eq : run₂ NZ cZ = (.ret aZ, (run₂ NZ cZ).2) := rfl

theorem stepsZ : Steps₂ cZ (.ret aZ, (run₂ NZ cZ).2) := by
  have h := run₂_steps NZ cZ
  rw [rZ_eq] at h
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem evZ : Atom.eval aZ = some wZ := rfl

/-- **cares_size_x86_closedZ.** W5 at the finishing run itself: no hypothesis is left. -/
def cares_size_x86_closedZ := cares_size_x86_runZ aZ (run₂ NZ cZ).2 wZ stepsZ evZ

/-- The ground (harness/headline_apps.py reads a library `example` that applies a listed theorem): `cares_size_x86_value`
itself at every closed argument. -/
example := cares_size_x86_value p0Z 1 2 fnZ hz0Z hzLZ hzeroZ hnzZ hz63Z σZ Store.empty regionZ dZ wfZu plZu
  clZu hnRZ (ilen := ilen15) (base := base0) (C := CZ) (p := PZ) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesZ
  needMainZ needTblZ layZ_ok hcanonZ retcZ stubZ (cpu := cpuZ) driverCall_z rfl hliveZ aZ (run₂ NZ cZ).2 wZ stepsZ evZ

end Brownfield.S2BX

#check @Brownfield.S2BX.cares_size_x86_runZ
#check @Brownfield.S2BX.cares_size_x86_closedZ
#print axioms Brownfield.S2BX.layZ_ok
#print axioms Brownfield.S2BX.driverCall_z
#print axioms Brownfield.S2BX.cares_size_x86_runZ
#print axioms Brownfield.S2BX.cares_size_x86_closedZ
