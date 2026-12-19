/-
  S4 for DEFLATE (PREDICTIONS-S4-DEFLATE-AT.md): the compiled DEFLATE program at the addresses of `run.c`. The layout `layD` is that
  file's start state with the two rooms er and sr as variables; `ilen` is any function to 1 … 15.
    deflate_at    for every input: the machine is at the loop head with the answer of `VIRDeflate.run` in memory, or it has left the
                  loop with the status RES
    start_exists  a machine in the start state exists
    start_cells   what the start state's region holds, cell by cell
  It composes `K7.deflate_x86_NS` (source program to the x86 model) with the proof of `VIRDeflate.Step.correct` (source program to the
  meaning of DEFLATE). `fwd_cells` is `fwd_of_bodies` with a stronger conclusion: the cells, not their natural-number reading.
  The placement lemmas follow k7/probes/KSWit.lean, which cannot be imported, with the lengths a variable.
  Environment of the `#eval` at the end: S4_JOBS (name TAB path TAB reading TAB OUTMAX), S4_OUT. Without S4_JOBS it prints the layout only.
-/
import K7.DriverKS
import K7.DeflateRoom
import K7.DeflateTurns
import VIRDeflate.Bytes

open VIRL1 VIRL2 VIRC K5 K7 VIRDeflate VIRDeflate.Step

namespace S4D
set_option maxRecDepth 200000

/-! ## The numbers of `run.c` -/

abbrev T : Table := (lower2T [tcap] stepT []).2
abbrev M : WCode := (lower2T [tcap] stepT []).1

def base : W := 0x200000000000
def H : W := 0x200001000000
def X : W := 0x200001001000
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
/-- The word in cell i. -/
def word (m : X86.Mem) (i : Nat) : W := S3.rd m (cellAt i)
/-- A bound on the region's cells when the input and OUTMAX are below 2 ^ 32. -/
def Nmax : Nat := 2 ^ 33 + 3624

abbrev C (ilen : X86.Op → Nat) : S3.Ctx3 := S3.ctxOf ilen T M base
/-- The driver loop. -/
abbrev loop : List S3.AI := S3.loopCode base env0 X H
/-- The program: lower3's checked code at `base`, the driver loop at `H`. -/
def P (ilen : X86.Op → Nat) : X86.Program := { code := (S3.lower3 ilen T M base).code ++ S3.asm (C ilen) H loop }

/-- The start state's layout, with er bytes of ENV room and sr of STACK room. -/
def layD (ilen : X86.Op → Nat) (er sr : Nat) (σ : Store) : S3.Lay3 where
  envLo := env0 - BitVec.ofNat 64 er
  envTop := envTop
  env0 := env0
  stkLo := rsp0 - BitVec.ofNat 64 sr
  rsp0 := rsp0
  ret0 := H + 5
  buf := buf
  bufN := 512
  cb := cb
  stubRet := base + BitVec.ofNat 64 (S3.bytes (C ilen) (S3.stubHead (C ilen)))
  live := VIRBridge.Live σ scaleLay

/-! ## The layout premise -/

theorem p_eq : p = 4399120252928 := by decide

theorem region_bd {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

section
variable {σ : Store} {N : Nat} (hR : σ.R = Finmap.singleton p N)
include hR

theorem lkR : σ.R.lookup p = some N := by rw [hR]; exact Finmap.lookup_singleton_eq

theorem lkR_inv {q : Int} {n : Nat} (hq : σ.R.lookup q = some n) : q = p ∧ n = N := by
  have hm := Finmap.mem_of_lookup_eq_some hq
  rw [hR, Finmap.mem_singleton] at hm
  subst hm
  rw [lkR hR] at hq
  exact ⟨rfl, (Option.some.inj hq).symm⟩

theorem placed (hN : N ≤ Nmax) : Placed σ := by
  intro q n hq
  obtain ⟨rfl, rfl⟩ := lkR_inv hR hq
  rw [p_eq]; unfold Nmax at hN; constructor <;> omega

end

theorem scaleLay_p : (scaleLay p).toNat = region := by decide

theorem cellAt_toNat {i : Nat} (hi : i < Nmax) : (cellAt i).toNat = region + 8 * i := by
  rw [cellAt, BitVec.toNat_ofNat]; unfold region; unfold Nmax at hi; omega

theorem cellAddr_p {i : Nat} (hi : i < Nmax) : cellAddr (scaleLay p) (BitVec.ofNat 64 i) = cellAt i := by
  apply BitVec.eq_of_toNat_eq
  rw [cellAddr_toNat _ _ (by rw [scaleLay_p]; unfold region; unfold Nmax at hi; omega), scaleLay_p, cellAt_toNat hi]

/-- A live byte lies in the region. -/
theorem live_bd {σ : Store} {N : Nat} (hR : σ.R = Finmap.singleton p N) (hN : N ≤ Nmax) {ilen er sr} {a : W}
    (h : S3.inLive (layD ilen er sr σ) a) : region ≤ a.toNat ∧ a.toNat < region + 8 * N := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  obtain ⟨rfl, rfl⟩ := lkR_inv hR hq
  rw [cellAddr_p (by omega)] at hc
  have h1 := cellAt_toNat (i := i) (by omega)
  have := region_bd (by rw [h1]; unfold region; unfold Nmax at hN; omega) hc
  omega

theorem envLo_toNat {er : Nat} (h : er ≤ 65520) : (env0 - BitVec.ofNat 64 er).toNat = 0x20010000FFF0 - er := by
  unfold env0; bv_omega

theorem stkLo_toNat {sr : Nat} (h : sr ≤ 65528) : (rsp0 - BitVec.ofNat 64 sr).toNat = 0x20011000FFF8 - sr := by
  unfold rsp0; bv_omega

/-- **The layout premise holds at these addresses.** -/
theorem layD_ok {σ : Store} {N : Nat} (hR : σ.R = Finmap.singleton p N) (hN : N ≤ Nmax) (hw : σ.WF) (hc : CellsInR σ)
    {ilen : X86.Op → Nat} {er sr : Nat} (her : er ≤ 65520) (hsr : sr ≤ 65528) : (layD ilen er sr σ).Ok := by
  have e1 : (layD ilen er sr σ).envLo.toNat = 0x20010000FFF0 - er := envLo_toNat her
  have e2 : (layD ilen er sr σ).envTop.toNat = 0x200100010000 := by show envTop.toNat = _; decide
  have e3 : (layD ilen er sr σ).env0.toNat = 0x20010000FFF0 := by show env0.toNat = _; decide
  have e4 : (layD ilen er sr σ).stkLo.toNat = 0x20011000FFF8 - sr := stkLo_toNat hsr
  have e5 : (layD ilen er sr σ).rsp0.toNat = 0x20011000FFF8 := by show rsp0.toNat = _; decide
  have e6 : (layD ilen er sr σ).buf.toNat = 0x200120000000 := by show buf.toNat = _; decide
  have e7 : (layD ilen er sr σ).bufN = 512 := rfl
  have e8 : (layD ilen er sr σ).cb.toNat = 0x200130000000 := by show cb.toNat = _; decide
  have bB : ∀ a, S3.inBuf (layD ilen er sr σ) a → 0x200120000000 ≤ a.toNat ∧ a.toNat < 0x200120000000 + 4096 := fun a h => by
    have := region_bd (by omega) h; omega
  have bC : ∀ a, S3.inCb (layD ilen er sr σ) a → 0x200130000000 ≤ a.toNat ∧ a.toNat < 0x200130000000 + 32 := fun a h => by
    have := region_bd (by omega) h; omega
  have bL : ∀ a, S3.inLive (layD ilen er sr σ) a → region ≤ a.toNat := fun a h => (live_bd hR hN h).1
  have bE : ∀ a, S3.inEnv (layD ilen er sr σ) a → 0x20010000FFF0 - er ≤ a.toNat ∧ a.toNat < 0x200100010000 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  have bS : ∀ a, S3.inStk (layD ilen er sr σ) a → 0x20011000FFF8 - sr ≤ a.toNat ∧ a.toNat < 0x200110010000 := fun a h => by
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
    live_sep := VIRBridge.sep_of_layout (loader_ok hw (placed hR hN) hc).1 }

/-! ## The code: its size and its addresses, for every assignment of lengths in 1 … 15 -/

/-- Close `a = b` by the kernel alone. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

theorem length_k (ilen : X86.Op → Nat) : (S3.allCode (C ilen) T M).length = 14173 := by kernel_rfl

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

/-- The code ends below H. -/
theorem bytes_k {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) : S3.bytes (C ilen) (S3.allCode (C ilen) T M) ≤ 212595 := by
  have := bytes_le (C := C ilen) (fun o => (h o).2) (S3.allCode (C ilen) T M)
  rw [length_k] at this; exact this

theorem bytes_loop {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) : S3.bytes (C ilen) loop ≤ 165 :=
  bytes_le (C := C ilen) (fun o => (h o).2) loop

theorem canonical_of_lt {v : W} (h : v.toNat < 2 ^ 47) : X86.canonical v = true := by
  have h0 : v >>> 47 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl
  simp [X86.canonical, h0]

/-- Every address of a placed list is between its start and its end. -/
theorem asm_bd (C : S3.Ctx3) (pc : W) (l : List S3.AI) (hpc : pc.toNat + S3.bytes C l < 2 ^ 64)
    {a : W} {i : X86.Instr} (hm : (a, i) ∈ S3.asm C pc l) : pc.toNat ≤ a.toNat ∧ a.toNat ≤ pc.toNat + S3.bytes C l := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < l.length := by rwa [S3.asm_length] at hj
  rw [S3.asm_getElem C pc l j hj'] at he
  have ha : S3.addrAt C pc l j = a := congrArg Prod.fst he
  subst ha
  have hle := S3.bytes_take_le C l j
  simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := pc.isLt
  omega

theorem at_app_left {q : X86.Program} {l : List (W × X86.Instr)} :
    ∀ a i, q.at? a = some i → ({ code := q.code ++ l } : X86.Program).at? a = some i := by
  intro a i h
  simp only [X86.Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, hri⟩ := h
  simp [X86.Program.at?, List.find?_append, hr, hri]

theorem at_app_right {q : X86.Program} {l : List (W × X86.Instr)} (hd : ∀ u ∈ q.code, ∀ r ∈ l, u.1 ≠ r.1) :
    ∀ a i, ({ code := l } : X86.Program).at? a = some i → ({ code := q.code ++ l } : X86.Program).at? a = some i := by
  intro a i h
  simp only [X86.Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, hri⟩ := h
  have hrm : r ∈ l := List.mem_of_find?_eq_some hr
  have hra : r.1 = a := by simpa using List.find?_some hr
  have hnone : q.code.find? (fun u => u.1 == a) = none := by
    rw [List.find?_eq_none]
    intro u hu
    simp only [beq_iff_eq]
    rw [← hra]
    exact hd u hu r hrm
  simp [X86.Program.at?, List.find?_append, hnone, hr, hri]

theorem base_toNat : base.toNat = 0x200000000000 := by decide
theorem H_toNat : H.toNat = 0x200001000000 := by decide

/-- The code and the loop share no address. -/
theorem apart_code {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    ∀ u ∈ (S3.lower3 ilen T M base).code, ∀ r ∈ S3.asm (C ilen) H loop, u.1 ≠ r.1 := by
  have h1 := bytes_k h; have h2 := bytes_loop h; have h3 := base_toNat; have h4 := H_toNat
  intro u hu r hr e
  have a1 := asm_bd (C ilen) base (S3.allCode (C ilen) T M) (by omega) (a := u.1) (i := u.2) hu
  have a2 := asm_bd (C ilen) H loop (by omega) (a := r.1) (i := r.2) hr
  rw [e] at a1
  omega

theorem sub_code {ilen : X86.Op → Nat} : ∀ a i, (S3.lower3 ilen T M base).at? a = some i → (P ilen).at? a = some i := at_app_left

theorem loop_code {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) : S3.CodeAt (C ilen) (P ilen) H loop := by
  have h2 := bytes_loop h; have h4 := H_toNat
  exact S3.codeAt_sub (at_app_right (apart_code h)) (S3.codeAt_asm (fun o => (h o).1) H _ (by omega))

theorem canon_code {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) :
    ∀ a i, (P ilen).at? a = some i → X86.canonical a = true := by
  have h1 := bytes_k h; have h2 := bytes_loop h; have h3 := base_toNat; have h4 := H_toNat
  intro a i hai
  have hm : (a, i) ∈ (P ilen).code := X86.at?_mem_at hai
  rcases List.mem_append.mp hm with hA | hB
  · have := asm_bd (C ilen) base (S3.allCode (C ilen) T M) (by omega) hA; exact canonical_of_lt (by omega)
  · have := asm_bd (C ilen) H loop (by omega) hB; exact canonical_of_lt (by omega)

theorem need_main : S3.needW M ≤ 512 := by decide +kernel
theorem need_table : ∀ x ∈ T, S3.needW x.2 ≤ 512 := by decide +kernel

/-! ## The start state -/

/-- Cells 0 … n − 1 of a region at b, each holding wm's word, on the empty memory. -/
def cellsMem (wm : WMem) (b : W) : Nat → X86.Mem
  | 0 => X86.Mem.empty
  | n + 1 => (cellsMem wm b n).writeN (cellAddr b (BitVec.ofNat 64 n)) (wm (cellAddr b (BitVec.ofNat 64 n))) 8

theorem cell_apart (b : W) {N k l : Nat} (hN : N ≤ 2 ^ 60) (hk : k < N) (hl : l < N) (hkl : k ≠ l) :
    VIRBridge.Apart (cellAddr b (BitVec.ofNat 64 k)) (cellAddr b (BitVec.ofNat 64 l)) := by
  intro i j hi hj e
  simp only [cellAddr] at e
  bv_omega

theorem cells_read (wm : WMem) (b : W) {N : Nat} (hN : N ≤ 2 ^ 60) : ∀ n i, i < n → n ≤ N →
    (cellsMem wm b n).readN (cellAddr b (BitVec.ofNat 64 i)) 8 = wm (cellAddr b (BitVec.ofNat 64 i))
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hn => by
    show ((cellsMem wm b n).writeN _ _ 8).readN _ 8 = _
    by_cases hin : i = n
    · subst hin; exact VIRBridge.readN_writeN _ _ _
    · rw [VIRBridge.readN_writeN_apart _ _ _ _ (cell_apart b hN (by omega) (by omega) (Ne.symm hin))]
      exact cells_read wm b hN n i (by omega) (by omega)

/-- The region's N cells, then the caller's four words: the two bounds in the control block and the capability's two words. -/
def memD (er sr : Nat) (σ : Store) (N : Nat) : X86.Mem :=
  ((((cellsMem (scaleMem σ) (scaleLay p) N).writeN (cb + 16) (env0 - BitVec.ofNat 64 er) 8).writeN (cb + 24)
    (rsp0 - BitVec.ofNat 64 sr) 8).writeN env0 (scaleLay p) 8).writeN (env0 + BitVec.ofNat 64 8) (BitVec.ofNat 64 N) 8

def cpuD (er sr : Nat) (σ : Store) (N : Nat) : X86.Cpu :=
  { regs := { r14 := buf, rbx := cb, r12 := env0, rsp := rsp0 + 8 }, rip := H, mem := memD er sr σ N }

open VIRBridge in
/-- `AtHead` at `cpuD`, for every store whose one region is N cells at p. -/
theorem atHead {σ : Store} {N : Nat} (hR : σ.R = Finmap.singleton p N) (hN : N ≤ Nmax) {ilen : X86.Op → Nat} {er sr : Nat}
    (hsr : 16 ≤ sr ∧ sr ≤ 65528) : S3.AtHead (layD ilen er sr σ) H (capWords scaleLay p N) (scaleMem σ) (cpuD er sr σ N) where
  stopped := rfl
  rip := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  cb16 := by
    show S3.rd (memD er sr σ N) (cb + 16) = env0 - BitVec.ofNat 64 er
    unfold memD S3.rd
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [env0, cb]; intro i j hi hj e; bv_omega)
  cb24 := by
    show S3.rd (memD er sr σ N) (cb + 24) = rsp0 - BitVec.ofNat 64 sr
    unfold memD S3.rd
    rw [readN_writeN_apart, readN_writeN_apart]
    · exact readN_writeN _ _ _
    all_goals (simp only [env0, cb]; intro i j hi hj e; bv_omega)
  rep := by
    rintro a ⟨q, n, i, hq, hi, rfl⟩
    obtain ⟨rfl, rfl⟩ := lkR_inv hR hq
    have hlt : ∀ j, j < 8 → region ≤ (cellAddr (scaleLay p) (BitVec.ofNat 64 i) + BitVec.ofNat 64 j).toNat := fun j hj =>
      (live_bd (ilen := ilen) (er := er) (sr := sr) hR hN ⟨_, ⟨p, n, i, lkR hR, hi, rfl⟩, j, hj, rfl⟩).1
    have hreg : region = 0x200200000000 := rfl
    show (memD er sr σ n).readN _ 8 = _
    unfold memD
    rw [readN_writeN_apart, readN_writeN_apart, readN_writeN_apart, readN_writeN_apart]
    · exact cells_read _ _ (show n ≤ 2 ^ 60 by unfold Nmax at hN; omega) n i hi (le_refl _)
    all_goals (simp only [env0, cb]; intro a b ha hb e; have := hlt b hb; rw [← e] at this; bv_omega)
  words := by
    intro j hj
    rcases j with _ | _ | j
    · show (memD er sr σ N).readN (env0 + BitVec.ofNat 64 (8 * 0)) 8 = scaleLay p
      simp only [Nat.mul_zero, BitVec.add_zero]
      unfold memD
      rw [readN_writeN_apart]
      · exact readN_writeN _ _ _
      simp only [env0]; intro i j hi hj e; bv_omega
    · show (memD er sr σ N).readN (env0 + BitVec.ofNat 64 (8 * 1)) 8 = BitVec.ofNat 64 N
      unfold memD
      exact readN_writeN _ _ _
    · simp [capWords] at hj
  hi := by show env0.toNat + 8 * 2 ≤ envTop.toNat; decide
  stk := by
    show (rsp0 - BitVec.ofNat 64 sr).toNat + 16 ≤ rsp0.toNat
    rw [stkLo_toNat hsr.2, show rsp0.toNat = 0x20011000FFF8 by decide]; omega

/-! ## DEFLATE's start store -/

section
variable (bs : ByteArray) (om : Nat) (lit : Bool)

/-- The cells of the region for this input. -/
abbrev cells : Nat := L0 (ofBytes bs).size om
/-- The start store for this input. -/
abbrev σ0 : Store := initStore (ofBytes bs) om lit p

/-- The start of the run: a machine at the loop head. -/
abbrev Start (ilen : X86.Op → Nat) (er sr : Nat) (s : X86.Cpu) : Prop :=
  S3.AtHead (layD ilen er sr (σ0 bs om lit)) H (capWords scaleLay p (cells bs om)) (scaleMem (σ0 bs om lit)) s

variable {bs om lit}

theorem cells_le (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) : cells bs om ≤ Nmax := by
  unfold cells L0 Nmax; rw [ofBytes_size]; omega

theorem shape0 (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) : Shape (Finmap.singleton p (cells bs om)) (σ0 bs om lit) :=
  initStore_shape (ofBytes_lt bs) (by rw [ofBytes_size]; exact hn) hom p

/-- **A machine in the start state exists**, for every input, OUTMAX, reading and rooms. -/
theorem start_exists (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) {ilen : X86.Op → Nat} {er sr : Nat} (hsr : 16 ≤ sr ∧ sr ≤ 65528) :
    Start bs om lit ilen er sr (cpuD er sr (σ0 bs om lit) (cells bs om)) := atHead (shape0 hn hom).reg (cells_le hn hom) hsr

/-- Cell i of a related store is in the machine's memory. -/
theorem word_of {σ σ' : Store} {N : Nat} (hR : σ.R = Finmap.singleton p N) (hN : N ≤ Nmax) {f : Int → Int} (hw : World σ' p N f)
    {m' : WMem} {m : X86.Mem} (hm : MemRel scaleLay σ' m') (hrep : VIRBridge.Rep m' m (VIRBridge.Live σ scaleLay)) {i : Nat} (hi : i < N) :
    word m i = BitVec.ofInt 64 (f i) := by
  unfold word
  rw [← cellAddr_p (by omega)]
  exact (hrep _ ⟨p, N, i, lkR hR, hi, rfl⟩).trans (hm p N hw.reg i hi _ (hw.cell i (by omega) (by omega)))

/-- **The region of every start state, cell by cell.** -/
theorem start_cells (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) {ilen : X86.Op → Nat} {er sr : Nat} {s : X86.Cpu}
    (h : Start bs om lit ilen er sr s) {i : Nat} (hi : i < cells bs om) :
    word s.mem i = BitVec.ofInt 64 (initCell (ofBytes bs) om lit i) := by
  have hS := shape0 (lit := lit) hn hom
  exact word_of hS.reg (cells_le hn hom) (initStore_world _ _ _ _)
    (loader_ok hS.wf (placed hS.reg (cells_le hn hom)) hS.cells).2 h.rep hi

/-- Between the input and the last 137 cells the start region is 0. -/
theorem initCell_rest {i : Nat} (h0 : 2080 + bs.size ≤ i) (h1 : i + 137 < cells bs om) : initCell (ofBytes bs) om lit i = 0 := by
  apply initCell_tail
  · rw [ofBytes_size]; omega
  · unfold cells L0 at h1; unfold X0; rw [ofBytes_size] at *; omega

end

/-! ## The answer -/

/-- What `run.c` reads when the mode cell is 98 or 99, for the answer the specification gives. -/
def Answer (b : Array Nat) (om : Nat) (lit : Bool) (m : X86.Mem) : Prop :=
  match VIRDeflate.run lit b om with
  | .ok o => word m 0 = 98 ∧ word m 3 = BitVec.ofNat 64 o.size ∧ o.size ≤ om ∧
      ∀ i, i < o.size → word m (2080 + b.size + i) = BitVec.ofNat 64 (o.getD i 0)
  | .error _ => word m 0 = 99

/-- The source program reaches the answer, in cells. The proof is `fwd_of_bodies`', which drops `Rel` at its end. -/
theorem fwd_cells (b : Array Nat) (om : Nat) (lit : Bool) (p : Int) (hb : ∀ x ∈ b, x < 256) :
    (∀ o, VIRDeflate.run lit b om = .ok o → ∃ k σ' f, iterS p k (initStore b om lit p) = some σ' ∧ World σ' p (L0 b.size om) f ∧
      f 0 = 98 ∧ f 3 = o.size ∧ o.size ≤ om ∧ ∀ i : Nat, i < o.size → f (2080 + b.size + i) = o.getD i 0) ∧
    (∀ r, VIRDeflate.run lit b om = .error r → ∃ k σ' f, iterS p k (initStore b om lit p) = some σ' ∧
      World σ' p (L0 b.size om) f ∧ f 0 = 99) := by
  obtain ⟨σ, f, hR0, hw, hi, hm, hbits, h1, h2, h3⟩ := init_to_hdr b om lit p
  have hR : Rel b om lit f ⟨0, #[]⟩ := ⟨hi, hbits, by rw [h1, h2]; rfl, by rw [h3]; rfl, fun i h => by simp at h⟩
  have hsim := blocks_sim (lit := lit) (p := p) hb (stored_sim hb) (fixed_sim hb) (dynamic_sim hb)
    (8 * b.size + 1) σ f ⟨0, #[]⟩ hw ⟨hR, hm, by omega⟩
  have hrun := run_adequate lit b om (8 * b.size + 1) (by omega)
  constructor
  · intro o ho
    rw [hrun] at ho
    rcases hg : go (blocks lit (8 * b.size + 1)) ⟨b, om⟩ ⟨0, #[]⟩ with r | ⟨u, s⟩
    · rw [hg] at ho; simp at ho
    · rw [hg] at ho
      simp only [Except.ok.injEq] at ho
      obtain ⟨σ', f', hR', hw', hRel, hmd⟩ := hsim.1 u s hg
      obtain ⟨k, hk⟩ := hR0.trans hR'
      subst ho
      have hle := hRel.inv.1.m_rng.2
      rw [hRel.m] at hle
      exact ⟨k, σ', f', hk, hw', hmd, hRel.m, by exact_mod_cast hle, hRel.out⟩
  · intro r hr
    rw [hrun] at hr
    rcases hg : go (blocks lit (8 * b.size + 1)) ⟨b, om⟩ ⟨0, #[]⟩ with r' | ⟨u, s⟩
    · obtain ⟨σ', f', hR', hw', hmd⟩ := hsim.2 r' hg
      obtain ⟨k, hk⟩ := hR0.trans hR'
      exact ⟨k, σ', f', hk, hw', hmd⟩
    · rw [hg] at hr; simp at hr

/-- The source program reaches a store whose image in memory is the answer. -/
theorem answer_of {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) :
    ∃ k σ', iterS p k (σ0 bs om lit) = some σ' ∧ ∀ (m' : WMem) (m : X86.Mem), MemRel scaleLay σ' m' →
      VIRBridge.Rep m' m (VIRBridge.Live (σ0 bs om lit) scaleLay) → Answer (ofBytes bs) om lit m := by
  have hR := (shape0 (lit := lit) hn hom).reg
  have hN := cells_le hn hom
  have hpos : 2080 + (ofBytes bs).size + om < cells bs om := by unfold cells L0; omega
  obtain ⟨hok, herr⟩ := fwd_cells (ofBytes bs) om lit p (ofBytes_lt bs)
  unfold Answer
  cases hr : VIRDeflate.run lit (ofBytes bs) om with
  | ok o =>
    obtain ⟨k, σ', f, hk, hw, h0, h3, hle, ho⟩ := hok o hr
    refine ⟨k, σ', hk, fun m' m hm hrep => ⟨?_, ?_, hle, fun i hi => ?_⟩⟩
    · rw [word_of hR hN hw hm hrep (by omega)]; simp [h0]
    · rw [word_of hR hN hw hm hrep (by omega)]
      show BitVec.ofInt 64 (f 3) = _
      rw [h3]; exact BitVec.ofInt_natCast ..
    · rw [word_of hR hN hw hm hrep (by omega)]
      have e := ho i hi
      push_cast
      rw [e]; exact BitVec.ofInt_natCast ..
  | error r =>
    obtain ⟨k, σ', f, hk, hw, h0⟩ := herr r hr
    refine ⟨k, σ', hk, fun m' m hm hrep => ?_⟩
    show word m 0 = 99
    rw [word_of hR hN hw hm hrep (by omega)]; simp [h0]

/-- **deflate_at.** The compiled DEFLATE program at `run.c`'s addresses: for every input below 2 ^ 32 bytes, every OUTMAX below 2 ^ 32,
either reading, every assignment of lengths in 1 … 15, every room, and every machine in the start state, the machine gets to the loop
head with the specification's answer in its memory, or it has left the loop with the status RES. -/
theorem deflate_at {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {er sr : Nat} (her : er ≤ 65520) (hsr : 16 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hs : Start bs om lit ilen er sr s) :
    ∃ n, ((X86.runP (P ilen) n s).rip = H ∧ (X86.runP (P ilen) n s).stopped = false ∧
        Answer (ofBytes bs) om lit (X86.runP (P ilen) n s).mem) ∨
      ((X86.runP (P ilen) n s).rip = X ∧ (X86.runP (P ilen) n s).stopped = false ∧ S3.rd (X86.runP (P ilen) n s).mem cb = S3.stRes) := by
  have hS := shape0 (lit := lit) hn hom
  have hN := cells_le hn hom
  have hp1 : p + (cells bs om : Int) ≤ 2 ^ 60 := by rw [p_eq]; unfold Nmax at hN; omega
  have hb := bytes_k hi
  obtain ⟨k, σ', hk, hans⟩ := answer_of (lit := lit) hn hom
  obtain ⟨n, ⟨ρw', m', hA, -, -, hm, -⟩ | hx⟩ := deflate_x86_NS (ofBytes_lt bs) (by rw [ofBytes_size]; exact hn) hom (by rw [p_eq]; decide) hp1
    (ilen := ilen) (base := base) (C := C ilen) (P := P ilen) (L := layD ilen er sr (σ0 bs om lit)) (H := H) (X := X) rfl sub_code
    (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide)) need_main need_table (layD_ok hS.reg hN hS.wf hS.cells her hsr.2) (canon_code hi)
    (show X86.canonical (H + 5) = true by decide) rfl (loop_code hi) (by decide) (by decide) (by decide) rfl (show 2 ≤ 512 by decide)
    (show env0.toNat + 8 * 2 ≤ envTop.toNat by decide) (fun _ h => h) hs k σ' hk
  · exact ⟨n, .inl ⟨hA.rip, hA.stopped, hans m' _ hm hA.rep⟩⟩
  · exact ⟨n, .inr hx⟩

/-! ## Closed instances: every premise discharged, every instruction 15 bytes, the test's room -/

def il15 : X86.Op → Nat := fun _ => 15
theorem il15_ok : ∀ o, 1 ≤ il15 o ∧ il15 o ≤ 15 := fun _ => ⟨by show 1 ≤ 15; decide, by show 15 ≤ 15; decide⟩

/-- zlib's raw stream for the one byte "a". -/
def oneA : ByteArray := ⟨#[0x4b, 0x04, 0x00]⟩
/-- A final block of the type that DEFLATE reserves. -/
def badType : ByteArray := ⟨#[0x07]⟩

theorem run_oneA : VIRDeflate.run false (ofBytes oneA) 64 = .ok #[97] := by kernel_rfl
theorem run_badType : ∃ r, VIRDeflate.run false (ofBytes badType) 64 = .error r := by
  have h : (match VIRDeflate.run false (ofBytes badType) 64 with | .ok _ => false | .error _ => true) = true := by kernel_rfl
  cases hr : VIRDeflate.run false (ofBytes badType) 64 with
  | ok o => rw [hr] at h; cases h
  | error r => exact ⟨r, rfl⟩

/-- The machine started on "a"'s stream: 98 in cell 0, 1 in cell 3, 97 in cell 2083; or RES. -/
theorem oneA_at : ∃ n, let s := X86.runP (P il15) n (cpuD 65520 65528 (σ0 oneA 64 false) (cells oneA 64))
    (s.rip = H ∧ s.stopped = false ∧ S3.rd s.mem 0x200200000000 = 98 ∧ S3.rd s.mem 0x200200000018 = 1 ∧
      S3.rd s.mem 0x200200004118 = 97) ∨
    (s.rip = X ∧ s.stopped = false ∧ S3.rd s.mem cb = S3.stRes) := by
  obtain ⟨n, ⟨h1, h2, h⟩ | h⟩ := deflate_at (bs := oneA) (om := 64) (lit := false) (by decide) (by decide) il15_ok (er := 65520)
    (sr := 65528) (by decide) (by decide) (start_exists (by decide) (by decide) (by decide))
  · unfold Answer at h
    rw [run_oneA] at h
    have h4 := h.2.2.2 0 (by decide)
    unfold word at h4
    rw [show cellAt (2080 + (ofBytes oneA).size + 0) = 0x200200004118 by decide +kernel] at h4
    exact ⟨n, .inl ⟨h1, h2, h.1, h.2.1, h4⟩⟩
  · exact ⟨n, .inr h⟩

/-- The machine started on the byte 07: 99 in cell 0; or RES. -/
theorem badType_at : ∃ n, let s := X86.runP (P il15) n (cpuD 65520 65528 (σ0 badType 64 false) (cells badType 64))
    (s.rip = H ∧ s.stopped = false ∧ S3.rd s.mem 0x200200000000 = 99) ∨
    (s.rip = X ∧ s.stopped = false ∧ S3.rd s.mem cb = S3.stRes) := by
  obtain ⟨n, ⟨h1, h2, h⟩ | h⟩ := deflate_at (bs := badType) (om := 64) (lit := false) (by decide) (by decide) il15_ok (er := 65520)
    (sr := 65528) (by decide) (by decide) (start_exists (by decide) (by decide) (by decide))
  · obtain ⟨r, hr⟩ := run_badType
    unfold Answer at h
    rw [hr] at h
    exact ⟨n, .inl ⟨h1, h2, h⟩⟩
  · exact ⟨n, .inr h⟩

/-! ## For the scripts: the layout, and the start region of each run -/

/-- The cells of the start region that are not 0, read from `initCell` over the cells `initCell_rest` leaves open. -/
def startImage (jobs out : String) : IO Unit := do
  let h ← IO.FS.Handle.mk out .write
  let mut runs := 0; let mut small := 0; let mut nz := 0
  for l in (← IO.FS.lines jobs) do
    let [name, path, rd, oms] := l.splitOn "\t" | throw (IO.userError s!"bad line {runs}")
    let bs ← IO.FS.readBinFile path
    let some om := oms.toNat? | throw (IO.userError s!"bad OUTMAX {oms}")
    let b := ofBytes bs
    let N := L0 b.size om
    runs := runs + 1
    if bs.size < 2 ^ 32 && om < 2 ^ 32 then small := small + 1
    h.putStr s!"J\t{name}\t{rd}\t{bs.size}\t{om}\t{N}\n"
    let mut text := ""
    for i in List.range (2080 + bs.size) ++ (List.range 137).map (N - 137 + ·) do
      let v := initCell b om (rd == "1") i
      if v ≠ 0 then
        text := text ++ s!"{i}\t{v}\n"; nz := nz + 1
        if text.utf8ByteSize > 100000 then h.putStr text; text := ""
    h.putStr text
  IO.println s!"S4-DAT-IMAGE runs {runs} below-2^32 {small} cells-not-0 {nz}"

def report : IO Unit := do
  let L := layD il15 65520 65528 (σ0 oneA 64 false)
  IO.println s!"S4-DAT-LAYOUT base={base.toNat} H={H.toNat} X={X.toNat} env0={L.env0.toNat} envTop={L.envTop.toNat} envLo={L.envLo.toNat} rsp0={L.rsp0.toNat} stkLo={L.stkLo.toNat} buf={L.buf.toNat} bufN={L.bufN} cb={L.cb.toNat} region={region}"
  match (← IO.getEnv "S4_JOBS"), (← IO.getEnv "S4_OUT") with
  | some j, some o => startImage j o
  | _, _ => IO.println "S4-DAT no jobs"

end S4D

#print axioms S4D.layD_ok
#print axioms S4D.start_exists
#print axioms S4D.start_cells
#print axioms S4D.initCell_rest
#print axioms S4D.length_k
#print axioms S4D.fwd_cells
#print axioms S4D.answer_of
#print axioms S4D.deflate_at
#print axioms S4D.run_oneA
#print axioms S4D.oneA_at
#print axioms S4D.badType_at
#eval S4D.report

/-! ## It never runs out of room (PREDICTIONS-S4-DEFLATE-ROOM.md): `deflate_at` without its RES alternative, for rooms of at least 328 and
192 bytes. Everything above this line but one `import` is as it was. -/

namespace S4D
set_option maxRecDepth 200000

theorem iter_add (p : Int) : ∀ (i j : Nat) (σ : Store), iterS p (i + j) σ = (iterS p i σ).bind (iterS p j)
  | 0, j, σ => by simp [iterS]
  | i + 1, j, σ => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [iterS]
    cases stepS p σ with
    | none => rfl
    | some σ₁ => simpa using iter_add p i j σ₁

/-- A store with the answer is a fixed point: every later iteration is at it. -/
theorem iter_stay {σs σ : Store} {L k : Nat} {f : Int → Int} (hk : iterS p k σs = some σ) (hw : World σ p L f) (hL : 0 < L)
    (ht : f 0 = 98 ∨ f 0 = 99) (j : Nat) : iterS p (k + j) σs = some σ := by
  have hs : stepS p σ = some σ := stepS_fixed hw hL ht
  have h : ∀ j, iterS p j σ = some σ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [iterS, hs, Option.bind_some, ih]
  rw [iter_add, hk]; exact h j

/-- `answer_of`, at every iteration from the k-th on. -/
theorem answer_stays {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) :
    ∃ k σ', (∀ j, iterS p (k + j) (σ0 bs om lit) = some σ') ∧ ∀ (m' : WMem) (m : X86.Mem), MemRel scaleLay σ' m' →
      VIRBridge.Rep m' m (VIRBridge.Live (σ0 bs om lit) scaleLay) → Answer (ofBytes bs) om lit m := by
  have hR := (shape0 (lit := lit) hn hom).reg
  have hN := cells_le hn hom
  have hpos : 2080 + (ofBytes bs).size + om < cells bs om := by unfold cells L0; omega
  obtain ⟨hok, herr⟩ := fwd_cells (ofBytes bs) om lit p (ofBytes_lt bs)
  unfold Answer
  cases hr : VIRDeflate.run lit (ofBytes bs) om with
  | ok o =>
    obtain ⟨k, σ', f, hk, hw, h0, h3, hle, ho⟩ := hok o hr
    refine ⟨k, σ', iter_stay hk hw (show 0 < cells bs om by omega) (.inl h0), fun m' m hm hrep => ⟨?_, ?_, hle, fun i hi => ?_⟩⟩
    · rw [word_of hR hN hw hm hrep (by omega)]; simp [h0]
    · rw [word_of hR hN hw hm hrep (by omega)]
      show BitVec.ofInt 64 (f 3) = _
      rw [h3]; exact BitVec.ofInt_natCast ..
    · rw [word_of hR hN hw hm hrep (by omega)]
      have e := ho i hi
      push_cast
      rw [e]; exact BitVec.ofInt_natCast ..
  | error r =>
    obtain ⟨k, σ', f, hk, hw, h0⟩ := herr r hr
    refine ⟨k, σ', iter_stay hk hw (show 0 < cells bs om by omega) (.inr h0), fun m' m hm hrep => ?_⟩
    show word m 0 = 99
    rw [word_of hR hN hw hm hrep (by omega)]; simp [h0]

/-- **deflate_room.** The compiled DEFLATE program at `run.c`'s addresses, for every input below 2 ^ 32 bytes, every OUTMAX below 2 ^ 32,
either reading, every assignment of lengths in 1 … 15, every ENV room from 328 bytes and STACK room from 192, and every machine in the
start state: after any number N of steps there is a later one at which the machine is at the loop head with the specification's answer
in its memory. There is no alternative. -/
theorem deflate_room {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {er sr : Nat} (her : 328 ≤ er ∧ er ≤ 65520) (hsr : 192 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hs : Start bs om lit ilen er sr s) (N : Nat) :
    ∃ n, N ≤ n ∧ (X86.runP (P ilen) n s).rip = H ∧ (X86.runP (P ilen) n s).stopped = false ∧
      Answer (ofBytes bs) om lit (X86.runP (P ilen) n s).mem := by
  have hS := shape0 (lit := lit) hn hom
  have hN := cells_le hn hom
  have hp1 : p + (cells bs om : Int) ≤ 2 ^ 60 := by rw [p_eq]; unfold Nmax at hN; omega
  have hb := bytes_k hi
  have hEnv : 8 * 41 ≤ env0.toNat - (env0 - BitVec.ofNat 64 er).toNat := by
    rw [envLo_toNat her.2, show env0.toNat = 0x20010000FFF0 by decide]; omega
  have hStk : 16 * (10 + 2) + 8 ≤ rsp0.toNat + 8 - (rsp0 - BitVec.ofNat 64 sr).toNat := by
    rw [stkLo_toNat hsr.2, show rsp0.toNat = 0x20011000FFF8 by decide]; omega
  obtain ⟨k, σ', hk, hans⟩ := answer_stays (lit := lit) hn hom
  obtain ⟨n, ρw', m', hkn, hA, -, -, hm, -⟩ := deflate_x86_room (ofBytes_lt bs) (by rw [ofBytes_size]; exact hn) hom (by rw [p_eq]; decide) hp1
    (ilen := ilen) (base := base) (C := C ilen) (P := P ilen) (L := layD ilen er sr (σ0 bs om lit)) (H := H) (X := X) rfl sub_code
    (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide)) need_main need_table (layD_ok hS.reg hN hS.wf hS.cells her.2 hsr.2) (canon_code hi)
    (show X86.canonical (H + 5) = true by decide) rfl (loop_code hi) (by decide) (by decide) (by decide) rfl (show 2 ≤ 512 by decide)
    (show env0.toNat + 8 * 2 ≤ envTop.toNat by decide) (fun _ h => h) hs hEnv hStk (k + N) σ' (hk N)
  exact ⟨n, by omega, hA.rip, hA.stopped, hans m' _ hm hA.rep⟩

/-- The program has no instruction at X. -/
theorem no_code_X {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) : (P ilen).at? X = none := by
  have h1 := bytes_k h; have h2 := bytes_loop h; have h3 := base_toNat; have h4 := H_toNat
  have h5 : X.toNat = 0x200001001000 := by decide
  cases hx : (P ilen).at? X with
  | none => rfl
  | some i =>
    exfalso
    have hm : (X, i) ∈ (P ilen).code := X86.at?_mem_at hx
    rcases List.mem_append.mp hm with hA | hB
    · have := asm_bd (C ilen) base (S3.allCode (C ilen) T M) (by omega) hA; omega
    · have := asm_bd (C ilen) H loop (by omega) hB; omega

/-- **never_out.** At no step is the machine at X, where the loop leaves to with every status but DONE. So it never returns RES. -/
theorem never_out {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {er sr : Nat} (her : 328 ≤ er ∧ er ≤ 65520) (hsr : 192 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hs : Start bs om lit ilen er sr s) (n : Nat) : (X86.runP (P ilen) n s).rip ≠ X := by
  intro hx
  obtain ⟨n', hn', -, hs', -⟩ := deflate_room hn hom hi her hsr hs (n + 1)
  obtain ⟨j, rfl⟩ : ∃ j, n' = n + (1 + j) := ⟨n' - n - 1, by omega⟩
  rw [X86.runP_add, X86.runP_add] at hs'
  generalize X86.runP (P ilen) n s = t at hx hs'
  have h1 : (X86.runP (P ilen) 1 t).stopped = true := by
    show (X86.stepP (P ilen) t).stopped = true
    unfold X86.stepP
    split
    · assumption
    · rw [hx, no_code_X hi]; cases h0 : t.ms <;> simp_all [X86.Cpu.halt, X86.Cpu.stopped]
  rw [X86.runP_stopped _ _ _ h1, h1] at hs'
  cases hs'

/-- "a"'s stream in the least room: 98 in cell 0, 1 in cell 3, 97 in cell 2083. -/
theorem oneA_room : ∃ n, let s := X86.runP (P il15) n (cpuD 328 192 (σ0 oneA 64 false) (cells oneA 64))
    s.rip = H ∧ s.stopped = false ∧ S3.rd s.mem 0x200200000000 = 98 ∧ S3.rd s.mem 0x200200000018 = 1 ∧ S3.rd s.mem 0x200200004118 = 97 := by
  obtain ⟨n, -, h1, h2, h⟩ := deflate_room (bs := oneA) (om := 64) (lit := false) (by decide) (by decide) il15_ok (er := 328)
    (sr := 192) (by decide) (by decide) (start_exists (by decide) (by decide) (by decide)) 0
  unfold Answer at h
  rw [run_oneA] at h
  have h4 := h.2.2.2 0 (by decide)
  unfold word at h4
  rw [show cellAt (2080 + (ofBytes oneA).size + 0) = 0x200200004118 by decide +kernel] at h4
  exact ⟨n, h1, h2, h.1, h.2.1, h4⟩

/-- The byte 07 in the least room: 99 in cell 0. -/
theorem badType_room : ∃ n, let s := X86.runP (P il15) n (cpuD 328 192 (σ0 badType 64 false) (cells badType 64))
    s.rip = H ∧ s.stopped = false ∧ S3.rd s.mem 0x200200000000 = 99 := by
  obtain ⟨n, -, h1, h2, h⟩ := deflate_room (bs := badType) (om := 64) (lit := false) (by decide) (by decide) il15_ok (er := 328)
    (sr := 192) (by decide) (by decide) (start_exists (by decide) (by decide) (by decide)) 0
  obtain ⟨r, hr⟩ := run_badType
  unfold Answer at h
  rw [hr] at h
  exact ⟨n, h1, h2, h⟩

end S4D

#print axioms S4D.answer_stays
#print axioms S4D.deflate_room
#print axioms S4D.never_out
#print axioms S4D.oneA_room
#print axioms S4D.badType_room
#print axioms K7.safe_static
#print axioms K7.safe_run
#print axioms K7.drv_iter_W
#print axioms K7.bit_runs
#print axioms K7.step_safe
#print axioms K7.deflate_x86_room

/-! ## A running time (PREDICTIONS-S4-DEFLATE-TIME.md): `deflate_room` with a bound on the number of steps. Everything above this line but one
`import` is as it was. -/

namespace S4D
set_option maxRecDepth 200000

/-- The iteration that has the answer is at most `Nbound` + 1, `Safety`'s bound. -/
theorem answer_by {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) :
    ∃ k σ', k ≤ Nbound bs.size om + 1 ∧ iterS p k (σ0 bs om lit) = some σ' ∧ ∀ (m' : WMem) (m : X86.Mem), MemRel scaleLay σ' m' →
      VIRBridge.Rep m' m (VIRBridge.Live (σ0 bs om lit) scaleLay) → Answer (ofBytes bs) om lit m := by
  obtain ⟨k, σ', hk, hans⟩ := answer_stays (lit := lit) hn hom
  obtain ⟨j, σ₂, hj, hit, hm⟩ := iter_reach stepSafe Φ_nonneg (ofBytes bs) om lit p (ofBytes_lt bs) (Nbound (ofBytes bs).size om + 1)
    (σ0 bs om lit) (initCell (ofBytes bs) om lit) (initStore_world _ om lit p) (Inv_init _ om lit) (by rw [Φ_init]; push_cast; omega)
  obtain ⟨f, hw, -, -⟩ := reach_inv (om := om) (lit := lit) (ofBytes_lt bs) j _ σ₂
    ⟨_, initStore_world _ om lit p, Inv_init _ om lit, Mag_init _ om lit⟩ hit
  have hpos : 0 < L0 (ofBytes bs).size om := by unfold L0; omega
  rw [modeOf_world hw hpos] at hm
  have h1 := iter_stay hit hw hpos hm k
  have h2 := hk j
  rw [Nat.add_comm, h1] at h2
  cases h2
  exact ⟨j, _, by rw [ofBytes_size] at hj; exact hj, hit, hans⟩

/-- **deflate_time.** The compiled DEFLATE program at `run.c`'s addresses, under the premises of `deflate_room`: after at most
4,320 (4,096 (2,048 + 8 n + OUTMAX) + 1) machine steps, for n bytes of input, the machine is at the loop head with the specification's answer in its
memory. -/
theorem deflate_time {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {er sr : Nat} (her : 328 ≤ er ∧ er ≤ 65520) (hsr : 192 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hs : Start bs om lit ilen er sr s) :
    ∃ n, n ≤ 4320 * (4096 * (2048 + 8 * bs.size + om) + 1) ∧ (X86.runP (P ilen) n s).rip = H ∧ (X86.runP (P ilen) n s).stopped = false ∧
      Answer (ofBytes bs) om lit (X86.runP (P ilen) n s).mem := by
  have hS := shape0 (lit := lit) hn hom
  have hN := cells_le hn hom
  have hp1 : p + (cells bs om : Int) ≤ 2 ^ 60 := by rw [p_eq]; unfold Nmax at hN; omega
  have hb := bytes_k hi
  have hEnv : 8 * 41 ≤ env0.toNat - (env0 - BitVec.ofNat 64 er).toNat := by
    rw [envLo_toNat her.2, show env0.toNat = 0x20010000FFF0 by decide]; omega
  have hStk : 16 * (10 + 2) + 8 ≤ rsp0.toNat + 8 - (rsp0 - BitVec.ofNat 64 sr).toNat := by
    rw [stkLo_toNat hsr.2, show rsp0.toNat = 0x20011000FFF8 by decide]; omega
  obtain ⟨k, σ', hkN, hk, hans⟩ := answer_by (lit := lit) hn hom
  obtain ⟨n, ρw', m', hkn, hA, -, -, hm, -⟩ := deflate_x86_time (ofBytes_lt bs) (by rw [ofBytes_size]; exact hn) hom (by rw [p_eq]; decide) hp1
    (ilen := ilen) (base := base) (C := C ilen) (P := P ilen) (L := layD ilen er sr (σ0 bs om lit)) (H := H) (X := X) rfl sub_code
    (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide)) need_main need_table (layD_ok hS.reg hN hS.wf hS.cells her.2 hsr.2) (canon_code hi)
    (show X86.canonical (H + 5) = true by decide) rfl (loop_code hi) (by decide) (by decide) (by decide) rfl (show 2 ≤ 512 by decide)
    (show env0.toNat + 8 * 2 ≤ envTop.toNat by decide) (fun _ h => h) hs hEnv hStk k σ' hk
  refine ⟨n, ?_, hA.rip, hA.stopped, hans m' _ hm hA.rep⟩
  unfold Nbound at hkN
  omega

/-- "a"'s stream of 3 bytes, in the least room: 98 in cell 0, 1 in cell 3 and 97 in cell 2083, within 37,795,926,240 steps. -/
theorem oneA_time : ∃ n ≤ 37795926240, let s := X86.runP (P il15) n (cpuD 328 192 (σ0 oneA 64 false) (cells oneA 64))
    s.rip = H ∧ s.stopped = false ∧ S3.rd s.mem 0x200200000000 = 98 ∧ S3.rd s.mem 0x200200000018 = 1 ∧ S3.rd s.mem 0x200200004118 = 97 := by
  obtain ⟨n, hb, h1, h2, h⟩ := deflate_time (bs := oneA) (om := 64) (lit := false) (by decide) (by decide) il15_ok (er := 328)
    (sr := 192) (by decide) (by decide) (start_exists (by decide) (by decide) (by decide))
  unfold Answer at h
  rw [run_oneA] at h
  have h4 := h.2.2.2 0 (by decide)
  unfold word at h4
  rw [show cellAt (2080 + (ofBytes oneA).size + 0) = 0x200200004118 by decide +kernel] at h4
  exact ⟨n, le_trans hb (by decide), h1, h2, h.1, h.2.1, h4⟩

/-- Any iteration whose mode is DONE or REJECT has the specification's answer. -/
theorem answer_end {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32) {j : Nat} {σ₂ : Store}
    (hit : iterS p j (σ0 bs om lit) = some σ₂) (hm : Terminal p σ₂) : ∀ (m' : WMem) (m : X86.Mem), MemRel scaleLay σ₂ m' →
      VIRBridge.Rep m' m (VIRBridge.Live (σ0 bs om lit) scaleLay) → Answer (ofBytes bs) om lit m := by
  obtain ⟨k, σ', hk, hans⟩ := answer_stays (lit := lit) hn hom
  obtain ⟨f, hw, -⟩ := init_reach_inv (ofBytes bs) om lit p (ofBytes_lt bs) j σ₂ hit
  have hpos : 0 < L0 (ofBytes bs).size om := by unfold L0; omega
  unfold Terminal at hm
  rw [modeOf_world hw hpos] at hm
  have h1 := iter_stay hit hw hpos hm k
  have h2 := hk j
  rw [Nat.add_comm, h1] at h2
  cases h2
  exact hans

/-- **deflate_time_phases.** The same with two rates: 2,048 turns of the loop at 4,320 steps each, which fill the program's bit table, and then 1,035 steps for
each of at most 4,096 (8 n + OUTMAX) + 2 turns. -/
theorem deflate_time_phases {bs : ByteArray} {om : Nat} {lit : Bool} (hn : bs.size < 2 ^ 32) (hom : om < 2 ^ 32)
    {ilen : X86.Op → Nat} (hi : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {er sr : Nat} (her : 328 ≤ er ∧ er ≤ 65520) (hsr : 192 ≤ sr ∧ sr ≤ 65528)
    {s : X86.Cpu} (hs : Start bs om lit ilen er sr s) :
    ∃ n, n ≤ 2048 * 4320 + 1035 * (4096 * (8 * bs.size + om) + 2) ∧ (X86.runP (P ilen) n s).rip = H ∧ (X86.runP (P ilen) n s).stopped = false ∧
      Answer (ofBytes bs) om lit (X86.runP (P ilen) n s).mem := by
  have hS := shape0 (lit := lit) hn hom
  have hN := cells_le hn hom
  have hp1 : p + (cells bs om : Int) ≤ 2 ^ 60 := by rw [p_eq]; unfold Nmax at hN; omega
  have hb := bytes_k hi
  have hEnv : 8 * 41 ≤ env0.toNat - (env0 - BitVec.ofNat 64 er).toNat := by
    rw [envLo_toNat her.2, show env0.toNat = 0x20010000FFF0 by decide]; omega
  have hStk : 16 * (10 + 2) + 8 ≤ rsp0.toNat + 8 - (rsp0 - BitVec.ofNat 64 sr).toNat := by
    rw [stkLo_toNat hsr.2, show rsp0.toNat = 0x20011000FFF8 by decide]; omega
  obtain ⟨k, σ', hk, ht, hkN⟩ := deflate_turns (ofBytes bs) om lit p (ofBytes_lt bs)
  have hans := answer_end hn hom hk ht
  obtain ⟨n, ρw', m', hkn, hA, -, -, hm, -⟩ := deflate_x86_turns (ofBytes_lt bs) (by rw [ofBytes_size]; exact hn) hom (by rw [p_eq]; decide) hp1
    (ilen := ilen) (base := base) (C := C ilen) (P := P ilen) (L := layD ilen er sr (σ0 bs om lit)) (H := H) (X := X) rfl sub_code
    (fun o => (hi o).1) (lt_of_le_of_lt hb (by decide)) need_main need_table (layD_ok hS.reg hN hS.wf hS.cells her.2 hsr.2) (canon_code hi)
    (show X86.canonical (H + 5) = true by decide) rfl (loop_code hi) (by decide) (by decide) (by decide) rfl (show 2 ≤ 512 by decide)
    (show env0.toNat + 8 * 2 ≤ envTop.toNat by decide) (fun _ h => h) hs hEnv hStk k σ' hk
  refine ⟨n, ?_, hA.rip, hA.stopped, hans m' _ hm hA.rep⟩
  rw [ofBytes_size] at hkN
  omega

end S4D

#print axioms S4D.answer_by
#print axioms S4D.deflate_time
#print axioms S4D.oneA_time
#print axioms S4D.answer_end
#print axioms S4D.deflate_time_phases
#print axioms K7.sim_step_t
#print axioms K7.cheap_static
#print axioms K7.cheap_run
#print axioms K7.s3_refines_t
#print axioms K7.drv_iter_T
#print axioms K7.bit_costs
#print axioms K7.step_cheap
#print axioms K7.deflate_x86_time
#print axioms K7.step_turn
#print axioms K7.table_phase
#print axioms K7.pays
#print axioms K7.deflate_turns
#print axioms K7.deflate_x86_turns
#print axioms S4D.apart_code
#print axioms S4D.atHead
#print axioms S4D.bytes_k
#print axioms S4D.bytes_loop
#print axioms S4D.cellAddr_p
#print axioms S4D.cellAt_toNat
#eval show Lean.Elab.Command.CommandElabM Unit from do
  IO.println s!"S4-KM the code form VIRC.WCode.mop is in this compiler: {(← Lean.getEnv).contains `VIRC.WCode.mop}"
