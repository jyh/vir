/-
  S4 for the router (PREDICTIONS-S4-ROUTER-AT.md): the router's theorem at the addresses of `run_router.c`. The layout `layS` is
  that file's start state with the two rooms er and sr as variables; `ilen` is any function to 1 … 15.
    router_at     checked router: a finishing source run ends DONE with its 87 cells, or OVF; a faulting one FAULT, or OVF; without
                  OVF when the source run stays in the signed range. RES in no case.
    want_done     where RouterOracle.lean says DONE, the machine returns DONE and the 87 cells are the oracle's
    want_fault    where it says FAULT, the machine returns FAULT
    want_done_u   want_done for the unchecked router, with sender and topic in [0, 4)
    router_time, router_time_u   router_at and want_done_u with a number of steps (PREDICTIONS-S4-ROUTER-TIME.md)
    router_back   the checked router is back within that number of steps, DONE, FAULT or OVF, with no condition on the source run
  `world`, `cell`, `iter`, `isDone`, `isRet` are RouterOracle.lean's text. `live`, the memory of the start state and its lemmas follow
  k7/probes/RouterWitP.lean, which cannot be imported.
  Environment of the `#eval`s at the end: S4_WORLDS (the test's worlds), S4_TABLE (the length table).
-/
import K7.TiedK
import K7.RouterAll
import K7.RouterTiedProved
import K7.TimeRun
import VIRL2.Preservation
import VIRL2.RTSubst

open VIRL1 VIRL2 VIRC VIRL3 K5 K7

namespace S4At
set_option maxRecDepth 200000

/-! ## The numbers of `run_router.c` -/

abbrev T : Table := (lower2T [tcap] F []).2
abbrev M : WCode := (lower2T [tcap] F []).1

def base : W := 0x200000000000
def env0 : W := 0x20010000FFF0
def envTop : W := 0x200100010000
def rsp0 : W := 0x20011000FFF8
def buf : W := 0x200120000000
def cb : W := 0x200130000000
def region : Nat := 0x200200000000
/-- The capability: the region's base in cells. -/
def p : Int := ((region / 8 : Nat) : Int)
/-- The address of cell i. -/
def cellAt (i : Nat) : W := BitVec.ofNat 64 (region + 8 * i)

/-- The compiler's context and program for lengths `ilen`, checked and unchecked. -/
abbrev Ck (ilen : X86.Op → Nat) : S3.Ctx3 := S3.ctxOf ilen T M base
abbrev Pk (ilen : X86.Op → Nat) : X86.Program := S3.lower3 ilen T M base
abbrev Cu (ilen : X86.Op → Nat) : S3.Ctx3 := S3.ctxOfU ilen T M base
abbrev Pu (ilen : X86.Op → Nat) : X86.Program := S3.lower3u ilen T M base

/-- The start state's layout, with er bytes of ENV room and sr of STACK room. -/
def layS (C : S3.Ctx3) (ret0 : W) (er sr : Nat) (σ : Store) : S3.Lay3 where
  envLo := env0 - BitVec.ofNat 64 er
  envTop := envTop
  env0 := env0
  stkLo := rsp0 - BitVec.ofNat 64 sr
  rsp0 := rsp0
  ret0 := ret0
  buf := buf
  bufN := 64
  cb := cb
  stubRet := base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C))
  live := VIRBridge.Live σ scaleLay

/-- The source program: F at the capability p. -/
abbrev prog : Tm₂ := instL 0 [(Atom.const (.cap p) : Atom₂)] F

/-! ## The layout premise -/

theorem p_eq : p = 4399120252928 := by decide

theorem region_bd {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

section
variable {σ : Store} (hR : σ.R = Finmap.singleton p 87)
include hR

theorem lkR : σ.R.lookup p = some 87 := by rw [hR]; exact Finmap.lookup_singleton_eq

theorem lkR_inv {q : Int} {n : Nat} (hq : σ.R.lookup q = some n) : q = p ∧ n = 87 := by
  have hm := Finmap.mem_of_lookup_eq_some hq
  rw [hR, Finmap.mem_singleton] at hm
  subst hm
  rw [lkR hR] at hq
  exact ⟨rfl, (Option.some.inj hq).symm⟩

theorem placed : Placed σ := by
  intro q n hq
  obtain ⟨rfl, rfl⟩ := lkR_inv hR hq
  rw [p_eq]; constructor <;> norm_num

end

theorem scaleLay_p : (scaleLay p).toNat = region := by decide

theorem cellAddr_p {i : Nat} (hi : i < 87) : cellAddr (scaleLay p) (BitVec.ofNat 64 i) = cellAt i := by
  apply BitVec.eq_of_toNat_eq
  rw [cellAddr_toNat _ _ (by rw [scaleLay_p]; unfold region; omega), scaleLay_p, cellAt, BitVec.toNat_ofNat]
  unfold region; omega

theorem cellAt_toNat {i : Nat} (hi : i < 87) : (cellAt i).toNat = region + 8 * i := by
  rw [cellAt, BitVec.toNat_ofNat]; unfold region; omega

/-- A live byte lies in the region's 696 bytes. -/
theorem live_bd {σ : Store} (hR : σ.R = Finmap.singleton p 87) {C ret0 er sr} {a : W}
    (h : S3.inLive (layS C ret0 er sr σ) a) : region ≤ a.toNat ∧ a.toNat < region + 696 := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  obtain ⟨rfl, rfl⟩ := lkR_inv hR hq
  rw [cellAddr_p hi] at hc
  have h1 := cellAt_toNat hi
  have := region_bd (by rw [h1]; unfold region; omega) hc
  omega

theorem envLo_toNat {er : Nat} (h : er ≤ 65520) : (env0 - BitVec.ofNat 64 er).toNat = 0x20010000FFF0 - er := by
  unfold env0; bv_omega

theorem stkLo_toNat {sr : Nat} (h : sr ≤ 65528) : (rsp0 - BitVec.ofNat 64 sr).toNat = 0x20011000FFF8 - sr := by
  unfold rsp0; bv_omega

/-- **The layout premise holds at these addresses.** -/
theorem layS_ok {σ : Store} (hR : σ.R = Finmap.singleton p 87) (hw : σ.WF) (hc : CellsInR σ) {C : S3.Ctx3} {ret0 : W}
    {er sr : Nat} (her : er ≤ 65520) (hsr : sr ≤ 65528) : (layS C ret0 er sr σ).Ok := by
  have e1 : (layS C ret0 er sr σ).envLo.toNat = 0x20010000FFF0 - er := envLo_toNat her
  have e2 : (layS C ret0 er sr σ).envTop.toNat = 0x200100010000 := by show envTop.toNat = _; decide
  have e3 : (layS C ret0 er sr σ).env0.toNat = 0x20010000FFF0 := by show env0.toNat = _; decide
  have e4 : (layS C ret0 er sr σ).stkLo.toNat = 0x20011000FFF8 - sr := stkLo_toNat hsr
  have e5 : (layS C ret0 er sr σ).rsp0.toNat = 0x20011000FFF8 := by show rsp0.toNat = _; decide
  have e6 : (layS C ret0 er sr σ).buf.toNat = 0x200120000000 := by show buf.toNat = _; decide
  have e7 : (layS C ret0 er sr σ).bufN = 64 := rfl
  have e8 : (layS C ret0 er sr σ).cb.toNat = 0x200130000000 := by show cb.toNat = _; decide
  have bB : ∀ a, S3.inBuf (layS C ret0 er sr σ) a → 0x200120000000 ≤ a.toNat ∧ a.toNat < 0x200120000000 + 512 := fun a h => by
    have := region_bd (by omega) h; omega
  have bC : ∀ a, S3.inCb (layS C ret0 er sr σ) a → 0x200130000000 ≤ a.toNat ∧ a.toNat < 0x200130000000 + 32 := fun a h => by
    have := region_bd (by omega) h; omega
  have bL : ∀ a, S3.inLive (layS C ret0 er sr σ) a → region ≤ a.toNat ∧ a.toNat < region + 696 := fun a h => live_bd hR h
  have bE : ∀ a, S3.inEnv (layS C ret0 er sr σ) a → 0x20010000FFF0 - er ≤ a.toNat ∧ a.toNat < 0x200100010000 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  have bS : ∀ a, S3.inStk (layS C ret0 er sr σ) a → 0x20011000FFF8 - sr ≤ a.toNat ∧ a.toNat < 0x200110010000 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  have hreg : region = 0x200200000000 := rfl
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
    live_sep := VIRBridge.sep_of_layout (loader_ok hw (placed hR) hc).1 }

/-! ## The code: its size and its addresses, for every assignment of lengths in 1 … 15 -/

/-- Close `a = b` by the kernel alone. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

theorem length_k (ilen : X86.Op → Nat) : (S3.allCode (Ck ilen) T M).length = 731 := by kernel_rfl
theorem length_u (ilen : X86.Op → Nat) : (S3.allCode (Cu ilen) T M).length = 651 := by kernel_rfl

theorem blen0_le {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (o : X86.Op) : S3.blen0 ilen o ≤ 15 := by
  cases o <;> first
    | exact h _
    | exact (by decide : (6 : Nat) ≤ 15)
    | exact (by decide : (5 : Nat) ≤ 15)
    | exact (by decide : (1 : Nat) ≤ 15)
    | (rename_i t; cases t <;> first | exact h _ | exact (by decide : (5 : Nat) ≤ 15))

theorem size_le {C : S3.Ctx3} (h : ∀ o, C.ilen o ≤ 15) : ∀ i : S3.AI, S3.AI.size C i ≤ 15
  | .op o => Nat.max_le.mpr ⟨by omega, blen0_le h o⟩
  | .jccA _ _ => by show 6 ≤ 15; omega
  | .jmpA _ => by show 5 ≤ 15; omega
  | .callA _ => by show 5 ≤ 15; omega

theorem bytes_le {C : S3.Ctx3} (h : ∀ o, C.ilen o ≤ 15) : ∀ l : List S3.AI, S3.bytes C l ≤ 15 * l.length
  | [] => by simp [S3.bytes]
  | i :: l => by
    rw [S3.bytes_cons, List.length_cons]
    have := bytes_le h l; have := size_le h i; omega

theorem bytes_k {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) : S3.bytes (Ck ilen) (S3.allCode (Ck ilen) T M) ≤ 10965 := by
  have := bytes_le (C := Ck ilen) (fun o => (h o).2) (S3.allCode (Ck ilen) T M)
  rw [length_k] at this; exact this
theorem bytes_u {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) : S3.bytes (Cu ilen) (S3.allCode (Cu ilen) T M) ≤ 10965 := by
  have := bytes_le (C := Cu ilen) (fun o => (h o).2) (S3.allCode (Cu ilen) T M)
  rw [length_u] at this; omega

theorem canonical_of_lt {v : W} (h : v.toNat < 2 ^ 47) : X86.canonical v = true := by
  have h0 : v >>> 47 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl
  simp [X86.canonical, h0]

/-- Every address of a list placed at `base` is canonical, when its bytes are at most 10,965. -/
theorem canon_of {C : S3.Ctx3} {l : List S3.AI} (hb : S3.bytes C l ≤ 10965) {a : W} {i : X86.Instr}
    (hm : (a, i) ∈ S3.asm C base l) : X86.canonical a = true := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < l.length := by rwa [S3.asm_length] at hj
  rw [S3.asm_getElem C base l j hj'] at he
  have ha : S3.addrAt C base l j = a := congrArg Prod.fst he
  subst ha
  have hle := S3.bytes_take_le C l j
  have hb0 : base.toNat = 0x200000000000 := by decide
  apply canonical_of_lt
  simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## RES is excluded: 280 bytes of ENV and 48 of STACK -/

theorem env_room {C ret0} {er sr : Nat} {σ : Store} (h : 280 ≤ er ∧ er ≤ 65520) :
    8 * S3.envM M 2 ≤ (layS C ret0 er sr σ).env0.toNat - (layS C ret0 er sr σ).envLo.toNat := by
  have e1 : (layS C ret0 er sr σ).envLo.toNat = 0x20010000FFF0 - er := envLo_toNat h.2
  have e3 : (layS C ret0 er sr σ).env0.toNat = 0x20010000FFF0 := by show env0.toNat = _; decide
  have e : S3.envM M 2 = 35 := by decide +kernel
  rw [e1, e3, e]; omega

theorem stk_room {C ret0} {er sr : Nat} {σ : Store} (h : 48 ≤ sr ∧ sr ≤ 65528) :
    16 * (S3.frD M + 2) + 8 ≤ (layS C ret0 er sr σ).rsp0.toNat + 8 - (layS C ret0 er sr σ).stkLo.toNat := by
  have e1 : (layS C ret0 er sr σ).stkLo.toNat = 0x20011000FFF8 - sr := stkLo_toNat h.2
  have e3 : (layS C ret0 er sr σ).rsp0.toNat = 0x20011000FFF8 := by show rsp0.toNat = _; decide
  have e : S3.frD M = 1 := by decide +kernel
  rw [e1, e3, e]; omega

/-! ## The start state exists -/

/-- Cells 0 … n − 1 of a region at b, each holding wm's word, on the empty memory. -/
def cellsMem (wm : WMem) (b : W) : Nat → X86.Mem
  | 0 => X86.Mem.empty
  | n + 1 => (cellsMem wm b n).writeN (cellAddr b (BitVec.ofNat 64 n)) (wm (cellAddr b (BitVec.ofNat 64 n))) 8

theorem cell_apart (b : W) {k l : Nat} (hk : k < 87) (hl : l < 87) (hkl : k ≠ l) :
    VIRBridge.Apart (cellAddr b (BitVec.ofNat 64 k)) (cellAddr b (BitVec.ofNat 64 l)) := by
  intro i j hi hj e
  simp only [cellAddr] at e
  bv_omega

theorem cells_read (wm : WMem) (b : W) : ∀ n i, i < n → n ≤ 87 →
    (cellsMem wm b n).readN (cellAddr b (BitVec.ofNat 64 i)) 8 = wm (cellAddr b (BitVec.ofNat 64 i))
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hn => by
    show ((cellsMem wm b n).writeN _ _ 8).readN _ 8 = _
    by_cases hin : i = n
    · subst hin; exact VIRBridge.readN_writeN _ _ _
    · rw [VIRBridge.readN_writeN_apart _ _ _ _ (cell_apart b (by omega) (by omega) (Ne.symm hin))]
      exact cells_read wm b n i (by omega) (by omega)

/-- The 87 cells, then the caller's five words: the return address, the two bounds in the control block, the capability's two words. -/
def memS (ret0 : W) (er sr : Nat) (σ : Store) : X86.Mem :=
  (((((cellsMem (scaleMem σ) (scaleLay p) 87).writeN rsp0 ret0 8).writeN (cb + 16) (env0 - BitVec.ofNat 64 er) 8).writeN (cb + 24)
    (rsp0 - BitVec.ofNat 64 sr) 8).writeN env0 (scaleLay p) 8).writeN (env0 + BitVec.ofNat 64 8) (BitVec.ofNat 64 87) 8

def cpuS (ret0 : W) (er sr : Nat) (σ : Store) : X86.Cpu :=
  { regs := { r14 := buf, rbx := cb, r12 := env0, rsp := rsp0 }, rip := base, mem := memS ret0 er sr σ }

open VIRBridge in
/-- **A machine in the start state exists**, for every world, every room with at least 16 bytes of STACK, and every return address. -/
theorem start_exists {σ : Store} (hR : σ.R = Finmap.singleton p 87) {C : S3.Ctx3} {ret0 : W} {er sr : Nat} (hsr : 16 ≤ sr ∧ sr ≤ 65528) :
    S3.DriverCall (layS C ret0 er sr σ) (capWords scaleLay p 87) (scaleMem σ) (cpuS ret0 er sr σ) ∧ (cpuS ret0 er sr σ).rip = base := by
  refine ⟨?_, rfl⟩
  exact {
    stopped := rfl
    r14 := rfl
    rbx := rfl
    r12 := rfl
    rsp := rfl
    ret := by
      show S3.rd (memS ret0 er sr σ) rsp0 = ret0
      unfold memS S3.rd
      rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
      · exact readN_writeN _ _ _
      all_goals (simp only [env0, rsp0, cb]; intro i j hi hj e; bv_omega)
    cb16 := by
      show S3.rd (memS ret0 er sr σ) (cb + 16) = env0 - BitVec.ofNat 64 er
      unfold memS S3.rd
      rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
      · exact readN_writeN _ _ _
      all_goals (simp only [env0, cb]; intro i j hi hj e; bv_omega)
    cb24 := by
      show S3.rd (memS ret0 er sr σ) (cb + 24) = rsp0 - BitVec.ofNat 64 sr
      unfold memS S3.rd
      rw [readN_writeN_apart, readN_writeN_apart]
      · exact readN_writeN _ _ _
      all_goals (simp only [env0, cb]; intro i j hi hj e; bv_omega)
    rep := by
      rintro a ⟨q, n, i, hq, hi, rfl⟩
      obtain ⟨rfl, rfl⟩ := lkR_inv hR hq
      have hlt : ∀ j, j < 8 → region ≤ (cellAddr (scaleLay p) (BitVec.ofNat 64 i) + BitVec.ofNat 64 j).toNat ∧
          (cellAddr (scaleLay p) (BitVec.ofNat 64 i) + BitVec.ofNat 64 j).toNat < region + 696 := fun j hj =>
        live_bd (C := C) (ret0 := ret0) (er := er) (sr := sr) hR ⟨_, ⟨p, 87, i, lkR hR, hi, rfl⟩, j, hj, rfl⟩
      have hreg : region = 0x200200000000 := rfl
      show (memS ret0 er sr σ).readN _ 8 = _
      unfold memS
      rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
      · exact cells_read _ _ 87 i hi (le_refl _)
      all_goals (simp only [env0, rsp0, cb]; intro a b ha hb e; have := hlt b hb; rw [← e] at this; bv_omega)
    words := by
      intro j hj
      rcases j with _ | _ | j
      · show (memS ret0 er sr σ).readN (env0 + BitVec.ofNat 64 (8 * 0)) 8 = scaleLay p
        simp only [Nat.mul_zero, BitVec.add_zero]
        unfold memS
        rw [readN_writeN_apart]
        · exact readN_writeN _ _ _
        simp only [env0]; intro i j hi hj e; bv_omega
      · show (memS ret0 er sr σ).readN (env0 + BitVec.ofNat 64 (8 * 1)) 8 = BitVec.ofNat 64 87
        unfold memS
        exact readN_writeN _ _ _
      · simp [capWords] at hj
    hi := by show env0.toNat + 8 * 2 ≤ envTop.toNat; decide
    stk := by
      show (rsp0 - BitVec.ofNat 64 sr).toNat + 16 ≤ rsp0.toNat
      rw [stkLo_toNat hsr.2, show rsp0.toNat = 0x20011000FFF8 by decide]; omega }

/-! ## The router's theorem at this layout -/

/-- The cells of σ' are in the machine's memory, each at its own address. -/
def CellsAre (σ' : Store) (m : X86.Mem) : Prop :=
  ∀ i : Nat, i < 87 → ∃ v, σ'.H.lookup (p + i) = some v ∧ inRange v = true ∧ S3.rd m (cellAt i) = BitVec.ofInt 64 v

theorem cellsAre_of {σ σ' : Store} {m' : WMem} {m : X86.Mem} (hR : σ.R = Finmap.singleton p 87) (hR' : σ'.R = Finmap.singleton p 87)
    (hl : Layout σ' scaleLay) (hm : MemRel scaleLay σ' m') (hrep : VIRBridge.Rep m' m (VIRBridge.Live σ scaleLay)) : CellsAre σ' m := by
  intro i hi
  obtain ⟨v, hv, hin⟩ := hl.cells p 87 (lkR hR') i hi
  refine ⟨v, hv, hin, ?_⟩
  rw [← cellAddr_p hi]
  exact (hrep _ ⟨p, 87, i, lkR hR, hi, rfl⟩).trans (hm p 87 (lkR hR') i hi v hv)

/-- **router_at.** The checked router at `run_router.c`'s addresses, for every world there, every assignment of lengths in 1 … 15,
every canonical return address, every ENV room from 280 bytes and STACK room from 48, and every machine in the start state. -/
theorem router_at {σ : Store} (hR : σ.R = Finmap.singleton p 87) (hw : σ.WF) (hc : CellsInR σ)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {ret0 : W} (hret : X86.canonical ret0 = true)
    {er sr : Nat} (her : 280 ≤ er ∧ er ≤ 65520) (hsr : 48 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hD : S3.DriverCall (layS (Ck ilen) ret0 er sr σ) (capWords scaleLay p 87) (scaleMem σ) s) (hrip : s.rip = base) :
    (∀ a σ' w, Steps₂ (prog, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stDone (X86.runP (Pk ilen) mm s) ∧ CellsAre σ' (X86.runP (Pk ilen) mm s).mem) ∨
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s)) ∧
    (∀ S, Steps₂ (prog, σ) S → Faults S → ∃ mm,
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stFault (X86.runP (Pk ilen) mm s) ∨
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s)) ∧
    (SrcInRange (prog, σ) →
      (∀ a σ' w, Steps₂ (prog, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
        S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stDone (X86.runP (Pk ilen) mm s) ∧ CellsAre σ' (X86.runP (Pk ilen) mm s).mem) ∧
      (∀ S, Steps₂ (prog, σ) S → Faults S → ∃ mm, S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stFault (X86.runP (Pk ilen) mm s))) := by
  obtain ⟨hl, hm⟩ := loader_ok hw (placed hR) hc
  have he := envRel_cap1 (T := T) (lay := scaleLay) (lkR hR)
  have h0 := s2_init [tcap] [true] F tcap _ _ F_typed F_wfB F_fnOk F_ok2 he hl hm
  have hb := bytes_k hi
  have lift : ∀ {n Wf}, WN T n (.run M (capWords scaleLay p 87) [], scaleMem σ) Wf → ∃ mm,
      S3.R3 (Ck ilen) (Pk ilen) (layS (Ck ilen) ret0 er sr σ) Wf (X86.runP (Pk ilen) mm s) := by
    intro n Wf hWN
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j', hj', -, hwhy, -, -⟩⟩ :=
      S3.s3_refines_from_s2 (L := layS (Ck ilen) ret0 er sr σ) rfl rfl (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide)) F_table
        (le_trans F_need (by show 5 ≤ 64; decide)) (by show ∀ x ∈ (lower2T [tcap] F []).2, _; rw [F_tbl_nil]; intro x hx; cases hx) (layS_ok hR hw hc her.2 hsr.2)
        (fun a i h => canon_of hb (X86.at?_mem_at h)) hret rfl hD hrip h0 (fun _ h => h) hWN
    · exact ⟨mm, hR3⟩
    · rw [show T = [] from F_tbl_nil] at hj'
      exact absurd hwhy (fun h => S3.resWhy_false hj' (env_room her) (stk_room hsr) h)
  have done := S3.compile_refines_mem_R [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table
    he hl hm
  have flt := (compile_refines [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table
    he hl hm).2.1
  have fin : ∀ a σ' w, Steps₂ (prog, σ) (.ret a, σ') → Atom.eval a = some w →
      (∃ mm, S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stDone (X86.runP (Pk ilen) mm s) ∧ CellsAre σ' (X86.runP (Pk ilen) mm s).mem) ∨
      (∃ k W', WN T k (.run M (capWords scaleLay p 87) [], scaleMem σ) W' ∧ W'.1 = .ovf) := by
    intro a σ' w hs hev
    rcases done a σ' w hs hev with ⟨j, ws, m', hWN, -, hl', hm', hR'⟩ | h
    · obtain ⟨mm, hRet, hcm, -, -⟩ := lift hWN
      exact .inl ⟨mm, hRet, cellsAre_of hR (hR'.trans hR) hl' hm' hcm.2.2.2⟩
    · exact .inr h
  have ovf : ∀ {k W'}, WN T k (.run M (capWords scaleLay p 87) [], scaleMem σ) W' → W'.1 = .ovf → ∃ mm,
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s) := by
    intro k W' hWN hov
    obtain ⟨st, wm⟩ := W'
    simp only at hov; subst hov
    obtain ⟨mm, hRet, -⟩ := lift hWN
    exact ⟨mm, hRet⟩
  have fault : ∀ {k W'}, WN T k (.run M (capWords scaleLay p 87) [], scaleMem σ) W' → W'.1 = .fault → ∃ mm,
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stFault (X86.runP (Pk ilen) mm s) := by
    intro k W' hWN hov
    obtain ⟨st, wm⟩ := W'
    simp only at hov; subst hov
    obtain ⟨mm, hRet, -⟩ := lift hWN
    exact ⟨mm, hRet⟩
  refine ⟨fun a σ' w hs hev => ?_, fun S hs hF => ?_, fun hsrc => ?_⟩
  · rcases fin a σ' w hs hev with ⟨mm, h⟩ | ⟨k, W', hWN, hov⟩
    · exact ⟨mm, .inl h⟩
    · obtain ⟨mm, h⟩ := ovf hWN hov; exact ⟨mm, .inr h⟩
  · obtain ⟨k, W', hWN, h | h⟩ := flt S hs hF
    · obtain ⟨mm, h⟩ := fault hWN h; exact ⟨mm, .inl h⟩
    · obtain ⟨mm, h⟩ := ovf hWN h; exact ⟨mm, .inr h⟩
  · have hno := compile_noovf [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table he hl hm hsrc
    refine ⟨fun a σ' w hs hev => ?_, fun S hs hF => ?_⟩
    · rcases fin a σ' w hs hev with h | ⟨k, W', hWN, hov⟩
      · exact h
      · exact absurd hov (hno k W' hWN)
    · obtain ⟨k, W', hWN, h | h⟩ := flt S hs hF
      · exact fault hWN h
      · exact absurd h (hno k W' hWN)

/-! ## The oracle's definitions (RouterOracle.lean's text, between the two marks) -/

-- ORACLE-BEGIN
def N : Nat := 87

/-- One region of 87 cells at p. -/
def world (p : Int) (c : Array Int) : Store :=
  ⟨(List.range N).foldl (fun h (i : Nat) => h.insert (p + ((i : Nat) : Int)) (c.getD i 0)) ∅, Finmap.singleton p N⟩

/-- Iterate a step function until it has no step; the number of steps too. -/
def iter (f : Tm₂ → Store → Option Config) : Nat → Nat → Config → Config × Nat
  | 0, n, c => (c, n)
  | k + 1, n, c => match f c.1 c.2 with
    | some c' => iter f k (n + 1) c'
    | none => (c, n)

def isDone (p : Int) (c : Config) : Bool :=
  match c.1 with
  | .ret a => match Atom.eval a with
    | some (.const (.cap q)) => decide (q = p)
    | _ => false
  | _ => false

def isRet : Tm₂ → Bool | .ret _ => true | _ => false

def cell (σ : Store) (a : Int) : Int := (σ.H.lookup a).getD 0
-- ORACLE-END

theorem world_lookup (c : Array Int) (a : Int) :
    (world p c).H.lookup a = if p ≤ a ∧ a < p + 87 then some (c.getD (a - p).toNat 0) else none := by
  have key : ∀ n : Nat, ((List.range n).foldl (fun h (i : Nat) => h.insert (p + ((i : Nat) : Int)) (c.getD i 0))
      (∅ : Finmap (fun _ : Int => Int))).lookup a = if p ≤ a ∧ a < p + n then some (c.getD (a - p).toNat 0) else none := by
    intro n
    induction n with
    | zero =>
      rw [if_neg (by push_cast; omega)]
      rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases ha : a = p + n
      · subst ha
        rw [Finmap.lookup_insert, if_pos (by push_cast; omega)]
        congr 2; omega
      · rw [Finmap.lookup_insert_of_ne _ ha, ih]
        by_cases h : p ≤ a ∧ a < p + n
        · rw [if_pos h, if_pos (by push_cast; omega)]
        · rw [if_neg h, if_neg (by push_cast; omega)]
  exact key 87

/-- `RegionAt`, for the oracle's world and the oracle's own function. -/
theorem world_regionAt (c : Array Int) : RegionAt p 87 (cell (world p c)) (world p c) := by
  refine ⟨rfl, fun a => ?_⟩
  unfold cell
  rw [world_lookup]
  by_cases h : p ≤ a ∧ a < p + 87
  · rw [if_pos h, if_pos (show Store.InRegion a p 87 from h)]; rfl
  · rw [if_neg h, if_neg (show ¬ Store.InRegion a p 87 from h)]

theorem world_wf (c : Array Int) : (world p c).WF where
  pos q n hq := by obtain ⟨-, rfl⟩ := lkR_inv (σ := world p c) rfl hq; decide
  disj q r n m hq hr hqr := by
    obtain ⟨rfl, -⟩ := lkR_inv (σ := world p c) rfl hq; obtain ⟨rfl, -⟩ := lkR_inv (σ := world p c) rfl hr; exact absurd rfl hqr
  domH a := by
    rw [← Finmap.lookup_isSome, world_lookup]
    constructor
    · intro h
      by_cases ha : p ≤ a ∧ a < p + 87
      · exact ⟨p, 87, lkR (σ := world p c) rfl, ha⟩
      · rw [if_neg ha] at h; cases h
    · rintro ⟨q, n, hq, hin⟩
      obtain ⟨rfl, rfl⟩ := lkR_inv (σ := world p c) rfl hq
      rw [if_pos (show p ≤ a ∧ a < p + 87 from hin)]; rfl

theorem world_inR {c : Array Int} (hc : ∀ i, i < 87 → inRange (c.getD i 0) = true) : CellsInR (world p c) := by
  intro a v h
  rw [world_lookup] at h
  split_ifs at h with ha
  rw [← Option.some.inj h]
  exact hc _ (by omega)

theorem iter_runC : ∀ (k n : Nat) (c : Config), (iter stepFn₂C k n c).1 = run₂C k c
  | 0, _, _ => rfl
  | k + 1, n, c => by
    simp only [iter, run₂C]
    cases stepFn₂C c.1 c.2 with
    | none => rfl
    | some c' => exact iter_runC k (n + 1) c'

theorem runC_steps : ∀ (k : Nat) (c : Config), Steps₂ c (run₂C k c)
  | 0, c => .refl c
  | k + 1, c => by
    simp only [run₂C]
    cases h : stepFn₂C c.1 c.2 with
    | none => exact .refl c
    | some c' =>
      simp only [stepFn₂C] at h
      split at h
      · exact .step (stepFn₂_sound h) (runC_steps k c')
      · cases h

theorem isDone_ret {c : Config} (h : isDone p c = true) : ∃ a, c.1 = .ret a ∧ Atom.eval a = some (.const (.cap p)) := by
  obtain ⟨t, σ⟩ := c
  cases t with
  | ret a =>
    refine ⟨a, rfl, ?_⟩
    simp only [isDone] at h
    split at h
    · rename_i q hq; rw [hq, of_decide_eq_true h]
    · cases h
  | _ => simp [isDone] at h

/-- The cells, read as the oracle reads them. -/
theorem cellsAre_cell {σ' : Store} {m : X86.Mem} (h : CellsAre σ' m) :
    ∀ i : Nat, i < 87 → S3.rd m (cellAt i) = BitVec.ofInt 64 (cell σ' (p + i)) := by
  intro i hi
  obtain ⟨v, hv, -, hr⟩ := h i hi
  rw [hr, cell, hv]; rfl

/-- **The region of every start state, cell by cell:** the word of cell i is the world's cell i. -/
theorem start_words {c : Array Int} (hc : ∀ i, i < 87 → inRange (c.getD i 0) = true) {C : S3.Ctx3} {ret0 : W} {er sr : Nat}
    {s : X86.Cpu} (hD : S3.DriverCall (layS C ret0 er sr (world p c)) (capWords scaleLay p 87) (scaleMem (world p c)) s)
    {i : Nat} (hi : i < 87) : S3.rd s.mem (cellAt i) = BitVec.ofInt 64 (c.getD i 0) := by
  have hR : (world p c).R = Finmap.singleton p 87 := rfl
  obtain ⟨hl, hm⟩ := loader_ok (world_wf c) (placed hR) (world_inR hc)
  obtain ⟨v, hv, -, h⟩ := cellsAre_of hR hR hl hm hD.rep i hi
  rw [h]
  rw [world_lookup, if_pos (by omega), show (p + (i : Int) - p).toNat = i by omega] at hv
  rw [Option.some.inj hv]

/-! ## Where the oracle says DONE or FAULT, so does the machine -/

section
variable {c : Array Int} (hc : ∀ i, i < 87 → inRange (c.getD i 0) = true)
  {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {ret0 : W} (hret : X86.canonical ret0 = true)
  {er sr : Nat} (her : 280 ≤ er ∧ er ≤ 65520) (hsr : 48 ≤ sr ∧ sr ≤ 65528) {s : X86.Cpu} {fuel : Nat}
include hc hi hret her hsr

/-- **want_done.** The checked source run from the test's world ends in `ret` of the capability, in range (the oracle's DONE): the
machine returns DONE, and its 87 words are that run's 87 cells. -/
theorem want_done (hD : S3.DriverCall (layS (Ck ilen) ret0 er sr (world p c)) (capWords scaleLay p 87) (scaleMem (world p c)) s)
    (hrip : s.rip = base) (hh : headB (iter stepFn₂C fuel 0 (prog, world p c)).1.1 = true)
    (hd : isDone p (iter stepFn₂C fuel 0 (prog, world p c)).1 = true) :
    ∃ mm, S3.Returned (layS (Ck ilen) ret0 er sr (world p c)) S3.stDone (X86.runP (Pk ilen) mm s) ∧
      ∀ i : Nat, i < 87 → S3.rd (X86.runP (Pk ilen) mm s).mem (cellAt i) =
        BitVec.ofInt 64 (cell (iter stepFn₂C fuel 0 (prog, world p c)).1.2 (p + i)) := by
  rw [iter_runC] at hh hd ⊢
  obtain ⟨a, ha, hev⟩ := isDone_ret hd
  have hs := runC_steps fuel (prog, world p c)
  generalize hk : run₂C fuel (prog, world p c) = k at *
  obtain ⟨t, σ'⟩ := k
  simp only at ha; subst ha
  have hsrc : SrcInRange (prog, world p c) :=
    srcInRange_runC fuel _ (by rw [hk]; exact srcInRange_ret (aInR_sound a hh))
  obtain ⟨mm, hRet, hcells⟩ := ((router_at (σ := world p c) rfl (world_wf c) (world_inR hc) hi hret her hsr hD hrip).2.2 hsrc).1
    a σ' _ hs hev
  exact ⟨mm, hRet, cellsAre_cell hcells⟩

/-- **want_fault.** The checked source run from the test's world stops in range, not at a `ret`, with no step (the oracle's FAULT): the
machine returns FAULT. -/
theorem want_fault (hD : S3.DriverCall (layS (Ck ilen) ret0 er sr (world p c)) (capWords scaleLay p 87) (scaleMem (world p c)) s)
    (hrip : s.rip = base) (hh : headB (iter stepFn₂C fuel 0 (prog, world p c)).1.1 = true)
    (hr : isRet (iter stepFn₂C fuel 0 (prog, world p c)).1.1 = false)
    (hn : (stepFn₂C (iter stepFn₂C fuel 0 (prog, world p c)).1.1 (iter stepFn₂C fuel 0 (prog, world p c)).1.2).isNone = true) :
    ∃ mm, S3.Returned (layS (Ck ilen) ret0 er sr (world p c)) S3.stFault (X86.runP (Pk ilen) mm s) := by
  rw [iter_runC] at hh hr hn
  have hs := runC_steps fuel (prog, world p c)
  have hst : stepFn₂ (run₂C fuel (prog, world p c)).1 (run₂C fuel (prog, world p c)).2 = none := by
    rw [stepFn₂C, if_pos hh] at hn; exact Option.isNone_iff_eq_none.mp hn
  have hsrc : SrcInRange (prog, world p c) := srcInRange_runC fuel _ (srcInRange_stuck hh hst)
  refine ((router_at (σ := world p c) rfl (world_wf c) (world_inR hc) hi hret her hsr hD hrip).2.2 hsrc).2 _ hs ⟨fun ht => ?_, fun c' h => ?_⟩
  · generalize run₂C fuel (prog, world p c) = k at *
    obtain ⟨t, σ'⟩ := k
    cases t <;> simp_all [Tm.IsTerminal, isRet]
  · have := step₂_complete h; rw [hst] at this; cases this

/-- **want_done_u.** `want_done` for the unchecked router, on the worlds whose sender and topic are in [0, 4). -/
theorem want_done_u (hD : S3.DriverCall (layS (Cu ilen) ret0 er sr (world p c)) (capWords scaleLay p 87) (scaleMem (world p c)) s)
    (hrip : s.rip = base) (hs0 : 0 ≤ SvA (cell (world p c)) p) (hs4 : SvA (cell (world p c)) p < 4)
    (ht0 : 0 ≤ TvA (cell (world p c)) p) (ht4 : TvA (cell (world p c)) p < 4)
    (hh : headB (iter stepFn₂C fuel 0 (prog, world p c)).1.1 = true) (hd : isDone p (iter stepFn₂C fuel 0 (prog, world p c)).1 = true) :
    ∃ mm, S3.Returned (layS (Cu ilen) ret0 er sr (world p c)) S3.stDone (X86.runP (Pu ilen) mm s) ∧
      ∀ i : Nat, i < 87 → S3.rd (X86.runP (Pu ilen) mm s).mem (cellAt i) =
        BitVec.ofInt 64 (cell (iter stepFn₂C fuel 0 (prog, world p c)).1.2 (p + i)) := by
  rw [iter_runC] at hh hd ⊢
  obtain ⟨a, ha, hev⟩ := isDone_ret hd
  have hs := runC_steps fuel (prog, world p c)
  generalize hk : run₂C fuel (prog, world p c) = k at *
  obtain ⟨t, σ'⟩ := k
  simp only at ha; subst ha
  have hsrc : SrcInRange (prog, world p c) :=
    srcInRange_runC fuel _ (by rw [hk]; exact srcInRange_ret (aInR_sound a hh))
  have hpl : Placed (world p c) := placed rfl
  have hb := bytes_u hi
  obtain ⟨hpost, mm, ⟨k, ws, m', -, -, hR3, -, hl', hm'⟩ | ⟨k, W', hWN, hov, -, -⟩ | ⟨j, Wr, hWN, hwhy, -⟩⟩ :=
    router_triple_x86_proved_tied_p (L := layS (Cu ilen) ret0 er sr (world p c)) (world_regionAt c) hs0 hs4 ht0 ht4 (world_wf c) hpl
      (world_inR hc) (ilen := ilen) (base := base) rfl rfl (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide)) (by show 5 ≤ 64; decide)
      (layS_ok rfl (world_wf c) (world_inR hc) her.2 hsr.2) (fun a i h => canon_of hb (X86.at?_mem_at h)) hret rfl hD hrip
      (fun _ h => h) hs hev
  · obtain ⟨hRet, hcm, -, -⟩ := hR3
    exact ⟨mm, hRet, cellsAre_cell (cellsAre_of rfl hpost.1 hl' hm' hcm.2.2.2)⟩
  · obtain ⟨hl, hm⟩ := loader_ok (world_wf c) hpl (world_inR hc)
    exact absurd hov (compile_noovf [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table
      (envRel_cap1 (lkR (σ := world p c) rfl)) hl hm hsrc k W' hWN)
  · rw [F_tbl_nil] at hWN
    exact absurd hwhy (fun h => S3.resWhy_false hWN (env_room her) (stk_room hsr) h)

end

/-! ## Closed instances: every premise discharged -/

/-- `five_exits`' emit world, with 9 in the CODE cell: LEN 24, the magic, sender 0, topic 0, its ACL cell 1, 5 tokens. -/
def cEmit : Array Int := (Array.replicate 87 0 |>.set! 0 24 |>.set! 1 9 |>.set! 3 49 |>.set! 4 71 |>.set! 5 83 |>.set! 6 77 |>.set! 67 1 |>.set! 83 5)
/-- The same with sender 5: its ACL cell is outside the region, and the source run has no step. -/
def cBad : Array Int := cEmit.set! 7 5

/-- Every instruction 15 bytes long. -/
abbrev il15 : X86.Op → Nat := fun _ => 15
theorem il15_ok : ∀ o, 1 ≤ il15 o ∧ il15 o ≤ 15 := fun _ => ⟨by show 1 ≤ 15; decide, by show 15 ≤ 15; decide⟩
def ret1 : W := 0x500000

/-- The oracle's run on the emit world writes 0 to CODE (cell 1) and 4 to the sender's bucket (cell 83). -/
theorem emit_cells : cell (iter stepFn₂C 80 0 (prog, world p cEmit)).1.2 (p + (1 : Nat)) = 0 ∧
    cell (iter stepFn₂C 80 0 (prog, world p cEmit)).1.2 (p + (83 : Nat)) = 4 := by decide +kernel

/-- **The emit world, on the x86 model, from the start state at the test's addresses:** DONE, the word at 0x200200000008 is 0 (it was 9),
and the word at 0x200200000298 is 4 (it was 5). -/
theorem emit_done : ∃ mm, S3.Returned (layS (Ck il15) ret1 65520 65528 (world p cEmit)) S3.stDone
      (X86.runP (Pk il15) mm (cpuS ret1 65520 65528 (world p cEmit))) ∧
    S3.rd (X86.runP (Pk il15) mm (cpuS ret1 65520 65528 (world p cEmit))).mem 0x200200000008 = 0 ∧
    S3.rd (X86.runP (Pk il15) mm (cpuS ret1 65520 65528 (world p cEmit))).mem 0x200200000298 = 4 := by
  obtain ⟨mm, h, hc⟩ := want_done (c := cEmit) (by decide +kernel) il15_ok (ret0 := ret1) (by decide) (er := 65520) (sr := 65528)
    (by decide) (by decide) (fuel := 80) (start_exists rfl (by decide)).1 rfl (by decide +kernel) (by decide +kernel)
  refine ⟨mm, h, (hc 1 (by decide)).trans ?_, (hc 83 (by decide)).trans ?_⟩
  · rw [emit_cells.1]; rfl
  · rw [emit_cells.2]; rfl

/-- Sender 5 from the same start state: FAULT. -/
theorem bad_fault : ∃ mm, S3.Returned (layS (Ck il15) ret1 65520 65528 (world p cBad)) S3.stFault
    (X86.runP (Pk il15) mm (cpuS ret1 65520 65528 (world p cBad))) :=
  want_fault (c := cBad) (by decide +kernel) il15_ok (by decide) (by decide) (by decide) (fuel := 80) (start_exists rfl (by decide)).1 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `emit_done` for the unchecked router. -/
theorem emit_done_u : ∃ mm, S3.Returned (layS (Cu il15) ret1 65520 65528 (world p cEmit)) S3.stDone
      (X86.runP (Pu il15) mm (cpuS ret1 65520 65528 (world p cEmit))) ∧
    S3.rd (X86.runP (Pu il15) mm (cpuS ret1 65520 65528 (world p cEmit))).mem 0x200200000008 = 0 ∧
    S3.rd (X86.runP (Pu il15) mm (cpuS ret1 65520 65528 (world p cEmit))).mem 0x200200000298 = 4 := by
  obtain ⟨mm, h, hc⟩ := want_done_u (c := cEmit) (by decide +kernel) il15_ok (ret0 := ret1) (by decide) (er := 65520) (sr := 65528)
    (by decide) (by decide) (fuel := 80) (start_exists rfl (by decide)).1 rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨mm, h, (hc 1 (by decide)).trans ?_, (hc 83 (by decide)).trans ?_⟩
  · rw [emit_cells.1]; rfl
  · rw [emit_cells.2]; rfl

/-! ## A running time (PREDICTIONS-S4-ROUTER-TIME.md) -/

section

/-- The router's word code makes no call into the table, and no run of it costs more than this. -/
theorem cost_main : noCall M = true ∧ tcost T.length M = 681 := ⟨by kernel_rfl, by kernel_rfl⟩

/-- **run_time.** At the test's addresses, checked (b) or not: whatever the word run of the router reaches, the machine matches within
684 steps. For the unchecked program, where no reached word state is a fault. -/
theorem run_time {b : Bool} {σ : Store} (hR : σ.R = Finmap.singleton p 87) (hw : σ.WF) (hc : CellsInR σ)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {C : S3.Ctx3} {P : X86.Program} (hC : C = S3.ctxOfB b ilen T M base)
    (hP : P = S3.lower3B b ilen T M base) (hb : S3.bytes C (S3.allCode C T M) ≤ 10965) {ret0 : W} (hret : X86.canonical ret0 = true)
    {er sr : Nat} (her : 280 ≤ er ∧ er ≤ 65520) (hsr : 48 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hD : S3.DriverCall (layS C ret0 er sr σ) (capWords scaleLay p 87) (scaleMem σ) s) (hrip : s.rip = base)
    (hnf : C.chk = false → ∀ k W₁, WN T k (.run M (capWords scaleLay p 87) [], scaleMem σ) W₁ → W₁.1 ≠ .fault)
    {n : Nat} {Wf : WSt × WMem} (hWN : WN T n (.run M (capWords scaleLay p 87) [], scaleMem σ) Wf) :
    ∃ mm, mm ≤ 684 ∧ S3.R3 C P (layS C ret0 er sr σ) Wf (X86.runP P mm s) := by
  obtain ⟨hl, hm⟩ := loader_ok hw (placed hR) hc
  have he := envRel_cap1 (T := T) (lay := scaleLay) (lkR hR)
  have h0 := s2_init [tcap] [true] F tcap _ _ F_typed F_wfB F_fnOk F_ok2 he hl hm
  obtain ⟨t, ht, hWC⟩ := cheap_static (tbl := T) (c := M) (k := []) cost_main.1 (by simp) _ _ hWN
  have hT0 : kcost T.length [] = 0 := rfl
  rw [cost_main.2, hT0] at ht
  have hcan : ∀ a i, P.at? a = some i → X86.canonical a = true := by
    intro a i h; subst hP; subst hC; exact canon_of hb (X86.at?_mem_at h)
  rcases s3_refines_t (L := layS C ret0 er sr σ) hC (by intro a i h; rw [hP]; exact h) (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide))
      F_table (le_trans F_need (by show 5 ≤ 64; decide))
      (by show ∀ x ∈ (lower2T [tcap] F []).2, _; rw [F_tbl_nil]; intro x hx; cases hx) (layS_ok hR hw hc her.2 hsr.2) hcan hret
      (by subst hC; rfl) hD hrip h0 (fun _ h => h) hnf hWC with ⟨mm, hmm, h⟩ | ⟨j, Wr, hj, hwhy⟩
  · exact ⟨mm, by omega, h⟩
  · rw [show T = [] from F_tbl_nil] at hj
    exact absurd hwhy (fun h => S3.resWhy_false hj (env_room her) (stk_room hsr) h)

/-- **router_time.** `router_at` with a running time: for every world, every assignment of lengths in 1 … 15, every return address, every
room and every machine that `router_at` allows, where the source run returns a value or faults, the checked router at `run_router.c`'s
addresses is back within 684 steps with `router_at`'s answers. For every world, with no condition on the source run, the machine is back within
684 steps: `router_back`, below. -/
theorem router_time {σ : Store} (hR : σ.R = Finmap.singleton p 87) (hw : σ.WF) (hc : CellsInR σ)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {ret0 : W} (hret : X86.canonical ret0 = true)
    {er sr : Nat} (her : 280 ≤ er ∧ er ≤ 65520) (hsr : 48 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hD : S3.DriverCall (layS (Ck ilen) ret0 er sr σ) (capWords scaleLay p 87) (scaleMem σ) s) (hrip : s.rip = base) :
    (∀ a σ' w, Steps₂ (prog, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm, mm ≤ 684 ∧
      ((S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stDone (X86.runP (Pk ilen) mm s) ∧ CellsAre σ' (X86.runP (Pk ilen) mm s).mem) ∨
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s))) ∧
    (∀ S, Steps₂ (prog, σ) S → Faults S → ∃ mm, mm ≤ 684 ∧
      (S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stFault (X86.runP (Pk ilen) mm s) ∨
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s))) ∧
    (SrcInRange (prog, σ) →
      (∀ a σ' w, Steps₂ (prog, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm, mm ≤ 684 ∧
        S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stDone (X86.runP (Pk ilen) mm s) ∧ CellsAre σ' (X86.runP (Pk ilen) mm s).mem) ∧
      (∀ S, Steps₂ (prog, σ) S → Faults S → ∃ mm, mm ≤ 684 ∧ S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stFault (X86.runP (Pk ilen) mm s))) := by
  obtain ⟨hl, hm⟩ := loader_ok hw (placed hR) hc
  have he := envRel_cap1 (T := T) (lay := scaleLay) (lkR hR)
  have hb := bytes_k hi
  have lift : ∀ {n Wf}, WN T n (.run M (capWords scaleLay p 87) [], scaleMem σ) Wf → ∃ mm, mm ≤ 684 ∧
      S3.R3 (Ck ilen) (Pk ilen) (layS (Ck ilen) ret0 er sr σ) Wf (X86.runP (Pk ilen) mm s) := by
    intro n Wf hWN
    exact run_time (b := true) hR hw hc hi rfl rfl hb hret her hsr hD hrip (fun h => by simp [S3.ctxOfB] at h) hWN
  have done := S3.compile_refines_mem_R [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table
    he hl hm
  have flt := (compile_refines [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table
    he hl hm).2.1
  have fin : ∀ a σ' w, Steps₂ (prog, σ) (.ret a, σ') → Atom.eval a = some w →
      (∃ mm, mm ≤ 684 ∧ S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stDone (X86.runP (Pk ilen) mm s) ∧ CellsAre σ' (X86.runP (Pk ilen) mm s).mem) ∨
      (∃ k W', WN T k (.run M (capWords scaleLay p 87) [], scaleMem σ) W' ∧ W'.1 = .ovf) := by
    intro a σ' w hs hev
    rcases done a σ' w hs hev with ⟨j, ws, m', hWN, -, hl', hm', hR'⟩ | h
    · obtain ⟨mm, hmm, hRet, hcm, -, -⟩ := lift hWN
      exact .inl ⟨mm, hmm, hRet, cellsAre_of hR (hR'.trans hR) hl' hm' hcm.2.2.2⟩
    · exact .inr h
  have ovf : ∀ {k W'}, WN T k (.run M (capWords scaleLay p 87) [], scaleMem σ) W' → W'.1 = .ovf → ∃ mm, mm ≤ 684 ∧
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s) := by
    intro k W' hWN hov
    obtain ⟨st, wm⟩ := W'
    simp only at hov; subst hov
    obtain ⟨mm, hmm, hRet, -⟩ := lift hWN
    exact ⟨mm, hmm, hRet⟩
  have fault : ∀ {k W'}, WN T k (.run M (capWords scaleLay p 87) [], scaleMem σ) W' → W'.1 = .fault → ∃ mm, mm ≤ 684 ∧
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stFault (X86.runP (Pk ilen) mm s) := by
    intro k W' hWN hov
    obtain ⟨st, wm⟩ := W'
    simp only at hov; subst hov
    obtain ⟨mm, hmm, hRet, -⟩ := lift hWN
    exact ⟨mm, hmm, hRet⟩
  refine ⟨fun a σ' w hs hev => ?_, fun S hs hF => ?_, fun hsrc => ?_⟩
  · rcases fin a σ' w hs hev with ⟨mm, hmm, h⟩ | ⟨k, W', hWN, hov⟩
    · exact ⟨mm, hmm, .inl h⟩
    · obtain ⟨mm, hmm, h⟩ := ovf hWN hov; exact ⟨mm, hmm, .inr h⟩
  · obtain ⟨k, W', hWN, h | h⟩ := flt S hs hF
    · obtain ⟨mm, hmm, h⟩ := fault hWN h; exact ⟨mm, hmm, .inl h⟩
    · obtain ⟨mm, hmm, h⟩ := ovf hWN h; exact ⟨mm, hmm, .inr h⟩
  · have hno := compile_noovf [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table he hl hm hsrc
    refine ⟨fun a σ' w hs hev => ?_, fun S hs hF => ?_⟩
    · rcases fin a σ' w hs hev with h | ⟨k, W', hWN, hov⟩
      · exact h
      · exact absurd hov (hno k W' hWN)
    · obtain ⟨k, W', hWN, h | h⟩ := flt S hs hF
      · exact fault hWN h
      · exact absurd h (hno k W' hWN)

/-- **router_time_u.** `want_done_u` with a running time: the unchecked router returns DONE, with the oracle's 87 cells, within 684 steps. -/
theorem router_time_u {c : Array Int} (hc : ∀ i, i < 87 → inRange (c.getD i 0) = true)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {ret0 : W} (hret : X86.canonical ret0 = true)
    {er sr : Nat} (her : 280 ≤ er ∧ er ≤ 65520) (hsr : 48 ≤ sr ∧ sr ≤ 65528) {s : X86.Cpu} {fuel : Nat}
    (hD : S3.DriverCall (layS (Cu ilen) ret0 er sr (world p c)) (capWords scaleLay p 87) (scaleMem (world p c)) s)
    (hrip : s.rip = base) (hs0 : 0 ≤ SvA (cell (world p c)) p) (hs4 : SvA (cell (world p c)) p < 4)
    (ht0 : 0 ≤ TvA (cell (world p c)) p) (ht4 : TvA (cell (world p c)) p < 4)
    (hh : headB (iter stepFn₂C fuel 0 (prog, world p c)).1.1 = true) (hd : isDone p (iter stepFn₂C fuel 0 (prog, world p c)).1 = true) :
    ∃ mm, mm ≤ 684 ∧ S3.Returned (layS (Cu ilen) ret0 er sr (world p c)) S3.stDone (X86.runP (Pu ilen) mm s) ∧
      ∀ i : Nat, i < 87 → S3.rd (X86.runP (Pu ilen) mm s).mem (cellAt i) =
        BitVec.ofInt 64 (cell (iter stepFn₂C fuel 0 (prog, world p c)).1.2 (p + i)) := by
  rw [iter_runC] at hh hd ⊢
  obtain ⟨a, ha, hev⟩ := isDone_ret hd
  have hs := runC_steps fuel (prog, world p c)
  generalize hk : run₂C fuel (prog, world p c) = k at *
  obtain ⟨t, σ'⟩ := k
  simp only at ha; subst ha
  have hsrc : SrcInRange (prog, world p c) :=
    srcInRange_runC fuel _ (by rw [hk]; exact srcInRange_ret (aInR_sound a hh))
  have hpl : Placed (world p c) := placed rfl
  have hb := bytes_u hi
  obtain ⟨hpost, -, ⟨k, ws, m', hWN, -, -, -, hl', hm'⟩ | ⟨k, W', hWN, hov, -, -⟩ | ⟨j, Wr, hWN, hwhy, -⟩⟩ :=
    router_triple_x86_proved_tied_p (L := layS (Cu ilen) ret0 er sr (world p c)) (world_regionAt c) hs0 hs4 ht0 ht4 (world_wf c) hpl
      (world_inR hc) (ilen := ilen) (base := base) rfl rfl (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide)) (by show 5 ≤ 64; decide)
      (layS_ok rfl (world_wf c) (world_inR hc) her.2 hsr.2) (fun a i h => canon_of hb (X86.at?_mem_at h)) hret rfl hD hrip
      (fun _ h => h) hs hev
  · obtain ⟨mm, hmm, hRet, hcm, -, -⟩ := run_time (b := false) rfl (world_wf c) (world_inR hc) hi rfl rfl hb hret her hsr hD hrip
      (fun _ j W₁ hj hf => by
        obtain ⟨-, hr⟩ := WN.det_stuck hWN rfl hj
        have := S3.wn_terminal hr (.inr hf)
        rw [← this] at hf; cases hf) hWN
    exact ⟨mm, hmm, hRet, cellsAre_cell (cellsAre_of rfl hpost.1 hl' hm' hcm.2.2.2)⟩
  · obtain ⟨hl, hm⟩ := loader_ok (world_wf c) hpl (world_inR hc)
    exact absurd hov (compile_noovf [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table
      (envRel_cap1 (lkR (σ := world p c) rfl)) hl hm hsrc k W' hWN)
  · rw [F_tbl_nil] at hWN
    exact absurd hwhy (fun h => S3.resWhy_false hWN (env_room her) (stk_room hsr) h)

/-- **emit_time.** A closed instance: the checked router on the emit world, every instruction 15 bytes long, returns DONE within 684 steps;
the word at 0x200200000008 is then 0 (it was 9), and the word at 0x200200000298 is 4 (it was 5). -/
theorem emit_time : ∃ mm, mm ≤ 684 ∧ S3.Returned (layS (Ck il15) ret1 65520 65528 (world p cEmit)) S3.stDone
      (X86.runP (Pk il15) mm (cpuS ret1 65520 65528 (world p cEmit))) ∧
    S3.rd (X86.runP (Pk il15) mm (cpuS ret1 65520 65528 (world p cEmit))).mem 0x200200000008 = 0 ∧
    S3.rd (X86.runP (Pk il15) mm (cpuS ret1 65520 65528 (world p cEmit))).mem 0x200200000298 = 4 := by
  have hc : ∀ i, i < 87 → inRange (cEmit.getD i 0) = true := by decide +kernel
  have hh : headB (iter stepFn₂C 80 0 (prog, world p cEmit)).1.1 = true := by decide +kernel
  have hd : isDone p (iter stepFn₂C 80 0 (prog, world p cEmit)).1 = true := by decide +kernel
  obtain ⟨e1, e2⟩ := emit_cells
  rw [iter_runC] at hh hd e1 e2
  obtain ⟨a, ha, hev⟩ := isDone_ret hd
  have hs := runC_steps 80 (prog, world p cEmit)
  generalize hk : run₂C 80 (prog, world p cEmit) = k at *
  obtain ⟨t, σ'⟩ := k
  simp only at ha; subst ha
  have hsrc : SrcInRange (prog, world p cEmit) := srcInRange_runC 80 _ (by rw [hk]; exact srcInRange_ret (aInR_sound a hh))
  obtain ⟨mm, hmm, hRet, hcells⟩ := ((router_time (σ := world p cEmit) rfl (world_wf cEmit) (world_inR hc) il15_ok (ret0 := ret1)
    (by decide) (er := 65520) (sr := 65528) (by decide) (by decide) (start_exists rfl (by decide)).1 rfl).2.2 hsrc).1 a σ' _ hs hev
  have hca := cellsAre_cell hcells
  exact ⟨mm, hmm, hRet, (hca 1 (by decide)).trans (by rw [e1]; rfl), (hca 83 (by decide)).trans (by rw [e2]; rfl)⟩

theorem scost_pos_of_noCall (nt : Nat) {c : WCode} (h : noCall c = true) : 1 ≤ scost nt c := by
  cases c <;> simp [noCall] at h <;> simp only [scost] <;> omega

/-- A word run of call-free code, with a call-free continuation, has at most `tcost + kcost` steps. -/
theorem wn_len_le_cost {tbl : Table} : ∀ (n : Nat) (c : WCode) (ρ : List W) (k : List (WCode × List W)) (m : WMem) (W₁ : WSt × WMem),
    noCall c = true → (∀ f ∈ k, noCall f.1 = true) → WN tbl n (.run c ρ k, m) W₁ → n ≤ tcost tbl.length c + kcost tbl.length k := by
  intro n
  induction n with
  | zero => intros; exact Nat.zero_le _
  | succ n ih =>
    intro c ρ k m W₁ hc hk hr
    cases hr with
    | step hs hr =>
      rename_i Wb
      obtain ⟨st, mb⟩ := Wb
      have h1 := scost_pos_of_noCall tbl.length hc
      have h2 := scost_le_tcost tbl.length hc
      cases st with
      | run cb ρb kb =>
        obtain ⟨g1, g2⟩ := noCall_step hc hk hs
        have hp := tcost_step (nt := tbl.length) hc hs
        have := ih cb ρb kb mb W₁ g1 g2 hr
        omega
      | done ws => cases hr with
        | refl => omega
        | step h _ => simp [stepW] at h
      | fault => cases hr with
        | refl => omega
        | step h _ => simp [stepW] at h
      | ovf => cases hr with
        | refl => omega
        | step h _ => simp [stepW] at h

/-- **router_back.** With `router_time`'s premises only, and no condition on the source run: the checked router is back within 684
steps, with DONE, FAULT or OVF, for every world, every assignment of lengths in 1 … 15, every return address, every room and
every machine that `router_at` allows. 700 source steps would be matched by at least 700 word steps or by a stop at OVF
(`compile_refines`), and a word run of `M` takes at most 681 (`wn_len_le_cost`, `cost_main`): so the word run stops at OVF, or the
source run stops within 700 steps, returning a value (which evaluates, by `preservation`) or faulting; `router_time` covers the last two.
Proved by the second reader of #173. -/
theorem router_back {σ : Store} (hR : σ.R = Finmap.singleton p 87) (hw : σ.WF) (hc : CellsInR σ)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {ret0 : W} (hret : X86.canonical ret0 = true)
    {er sr : Nat} (her : 280 ≤ er ∧ er ≤ 65520) (hsr : 48 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hD : S3.DriverCall (layS (Ck ilen) ret0 er sr σ) (capWords scaleLay p 87) (scaleMem σ) s) (hrip : s.rip = base) :
    ∃ mm, mm ≤ 684 ∧ (S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stDone (X86.runP (Pk ilen) mm s) ∨
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stFault (X86.runP (Pk ilen) mm s) ∨
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s)) := by
  obtain ⟨t1, t2, -⟩ := router_time hR hw hc hi hret her hsr hD hrip
  obtain ⟨hl, hm⟩ := loader_ok hw (placed hR) hc
  have he := envRel_cap1 (T := T) (lay := scaleLay) (lkR hR)
  have h3 := (compile_refines [tcap] [true] F tcap [.const (.cap p)] _ F_typed F_wfB F_fnOk F_ok2 rfl (good_cap p) F_table
    he hl hm).2.2
  have bound : ∀ n W', WN T n (.run M (capWords scaleLay p 87) [], scaleMem σ) W' → n ≤ 681 := by
    intro n W' h
    have := wn_len_le_cost n M _ [] _ W' cost_main.1 (by simp) h
    rw [cost_main.2] at this; simpa [kcost] using this
  -- the source's runtime typing along its run
  have hrt : RT [] [] [p] prog tcap := by
    have := RT.substC (Γ₁ := []) (Γ := []) (Δ₁ := []) (Δ := []) p rfl (RT.ofTyped F_typed)
    simpa [prog, instL] using this
  have hown : OwnAll [p] σ := by
    refine ⟨σ, Store.empty, ?_, (Store.union_empty σ).symm, ⟨87, hR, fun a => ?_⟩, rfl⟩
    · exact ⟨(Finmap.disjoint_empty _).symm _ _, (Finmap.disjoint_empty _).symm _ _⟩
    · rw [hw.domH]
      constructor
      · rintro ⟨q, n, hq, h⟩
        obtain ⟨rfl, rfl⟩ := lkR_inv hR hq
        exact h
      · intro h; exact ⟨p, 87, lkR hR, h⟩
  have keep : ∀ (c c' : Config), Steps₂ c c' → ∀ (Ω : List Int) (σq : Store), RT [] [] Ω c.1 tcap → OwnAll Ω σq →
      c.2 = σq ⊎ Store.empty → Store.WF c.2 → ∃ Ω', RT [] [] Ω' c'.1 tcap := by
    intro c c' h
    induction h with
    | refl c => intro Ω σq h _ _ _; exact ⟨Ω, h⟩
    | step hs _ ih =>
      intro Ω σq ht ho hq hwf
      rename_i c₁ c₂ c₃ _
      obtain ⟨e, τ⟩ := c₁
      obtain ⟨e', σ'⟩ := c₂
      simp only at ht hq hwf
      subst hq
      obtain ⟨Ω', σq', ht', ho', -, hσ', hwf'⟩ := preservation ht ho
        ⟨(Finmap.disjoint_empty _).symm _ _, (Finmap.disjoint_empty _).symm _ _⟩ hwf hs
      exact ih Ω' σq' ht' ho' hσ' hwf'
  have ovf : ∀ n W', WN T n (.run M (capWords scaleLay p 87) [], scaleMem σ) W' → W'.1 = .ovf → ∃ mm, mm ≤ 684 ∧
      S3.Returned (layS (Ck ilen) ret0 er sr σ) S3.stOvf (X86.runP (Pk ilen) mm s) := by
    intro n W' hWN hov
    obtain ⟨st, wm⟩ := W'
    simp only at hov; subst hov
    obtain ⟨mm, hmm, hRet, -⟩ := run_time (b := true) hR hw hc hi rfl rfl (bytes_k hi) hret her hsr hD hrip
      (fun h => by simp [S3.ctxOfB] at h) hWN
    exact ⟨mm, hmm, hRet⟩
  rcases src_classify (prog, σ) 700 with ⟨c', h'⟩ | ⟨k, c', -, h', hstop⟩
  · obtain ⟨n, W', hWN, hle | hov⟩ := h3 700 c' h'
    · have := bound n W' hWN; omega
    · obtain ⟨mm, hmm, h⟩ := ovf n W' hWN hov
      exact ⟨mm, hmm, .inr (.inr h)⟩
  · have hsteps := SrcN.to_steps h'
    obtain ⟨t, σ'⟩ := c'
    by_cases hr : ∃ a, t = .ret a
    · obtain ⟨a, rfl⟩ := hr
      obtain ⟨Ω', ht⟩ := keep _ _ hsteps [p] σ hrt hown (Store.union_empty σ).symm hw
      have hev : ∃ w, Atom.eval a = some w := by
        simp only at ht
        cases ht with
        | ret _ h => obtain ⟨v, hv, -⟩ := eval_total₂ a h; exact ⟨v, hv⟩
        | retCap h _ => simp at h
        | retCapC _ => exact ⟨_, rfl⟩
      obtain ⟨w, hw'⟩ := hev
      obtain ⟨mm, hmm, h⟩ := t1 a σ' w hsteps hw'
      rcases h with ⟨h, -⟩ | h
      · exact ⟨mm, hmm, .inl h⟩
      · exact ⟨mm, hmm, .inr (.inr h)⟩
    · have hf : Faults (t, σ') := ⟨fun hT => by cases t <;> first | exact hr ⟨_, rfl⟩ | exact hT, fun c'' h => hstop c'' h⟩
      obtain ⟨mm, hmm, h⟩ := t2 _ hsteps hf
      rcases h with h | h
      · exact ⟨mm, hmm, .inr (.inl h)⟩
      · exact ⟨mm, hmm, .inr (.inr h)⟩

end

/-! ## The premises, evaluated on the test's worlds and lengths; the layout, printed for layout_at.py -/

def env (k : String) : IO String := do
  match (← IO.getEnv k) with
  | some v => pure v
  | none => throw (IO.userError s!"{k} is not set")

def premises : IO Unit := do
  let mut n := 0; let mut okc := 0; let mut nd := 0; let mut nf := 0; let mut no := 0; let mut nu := 0; let mut nr := 0
  for l in (← IO.FS.lines (← env "S4_WORLDS")) do
    let [name, _, cs] := l.splitOn "\t" | throw (IO.userError s!"bad line {n}")
    let c := ((cs.splitOn " ").filterMap String.toInt?).toArray
    n := n + 1
    if c.size = 87 && (List.range 87).all (fun i => inRange (c.getD i 0)) then okc := okc + 1
    let k := (iter stepFn₂C 400 0 (prog, world p c)).1
    unless (stepFn₂C k.1 k.2).isNone do throw (IO.userError s!"{name}: out of fuel")
    let f := cell (world p c)
    let r4 := decide (0 ≤ SvA f p ∧ SvA f p < 4 ∧ 0 ≤ TvA f p ∧ TvA f p < 4)
    if r4 then nr := nr + 1
    if headB k.1 && isDone p k then
      nd := nd + 1
      if r4 then nu := nu + 1
    else if headB k.1 && !isRet k.1 then nf := nf + 1
    else no := no + 1
  let mut lens : List Nat := []
  for l in (← IO.FS.lines (← env "S4_TABLE")) do
    if let [_, m] := l.splitOn "\t" then
      match m.toNat? with
      | some v => lens := v :: lens
      | none => throw (IO.userError s!"bad length {l}")
  IO.println s!"S4-AT worlds {n} in-range {okc} want_done {nd} want_fault {nf} neither {no} sender-topic-in-[0,4) {nr} want_done_u {nu}"
  IO.println s!"S4-AT lengths {lens.length} min {lens.foldl min 1000} max {lens.foldl max 0}"
  let L := layS (Ck il15) ret1 65520 65528 (world p cEmit)
  IO.println s!"S4-AT-LAYOUT base={base.toNat} env0={L.env0.toNat} envTop={L.envTop.toNat} envLo={L.envLo.toNat} rsp0={L.rsp0.toNat} stkLo={L.stkLo.toNat} buf={L.buf.toNat} bufN={L.bufN} cb={L.cb.toNat} region={region} cells={N}"

end S4At

#print axioms S4At.layS_ok
#print axioms S4At.start_exists
#print axioms S4At.start_words
#print axioms S4At.length_k
#print axioms S4At.length_u
#print axioms S4At.router_at
#print axioms S4At.want_done
#print axioms S4At.want_fault
#print axioms S4At.want_done_u
#print axioms S4At.emit_done
#print axioms S4At.bad_fault
#print axioms S4At.emit_done_u
#print axioms S4At.emit_cells
#print axioms S4At.cost_main
#print axioms S4At.run_time
#print axioms S4At.router_time
#print axioms S4At.router_time_u
#print axioms S4At.emit_time
#print axioms S4At.scost_pos_of_noCall
#print axioms S4At.wn_len_le_cost
#print axioms S4At.router_back
#eval S4At.premises
#print axioms S4At.bytes_k
#print axioms S4At.bytes_u
#print axioms S4At.cellAddr_p
#print axioms S4At.cellAt_toNat
#print axioms S4At.env_room
#eval show Lean.Elab.Command.CommandElabM Unit from do
  IO.println s!"S4-KM the code form VIRC.WCode.mop is in this compiler: {(← Lean.getEnv).contains `VIRC.WCode.mop}"
