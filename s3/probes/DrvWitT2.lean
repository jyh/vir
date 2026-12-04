import S3.Driver3
import S3.SrcR
import S3.DriverN
import S3.Contain
import S3.Cross3
import S3.ResFree
import S3.Fragment3
import VIRL2.Programs
import S3.DriverS
import S3.TiedDrv
/- E-C2 witness: DriverS + refuter D's Wit.lean (verbatim) + the containment program. -/


/- Refuter D (vacuity), scratch. A CLOSED configuration for the five headlines at vir 1cc677e: a program with one capability
   argument, a store and a load, a one-cell region, and a concrete x86 machine state. Nothing here is a hypothesis. -/
open VIRC VIRL1 VIRL2 X86 S3

namespace D
set_option maxRecDepth 100000
set_option autoImplicit false

/-- store(c, 0, 9); x ← load(c', 0); ret c'. -/
def P : Tm₂ :=
  .letOp .store [.var 0, .const (.int 0), .const (.int 9)] tcap <|
  .letOp .load [.var 0, .const (.int 0)] tint <|
  .ret (.var 1)

theorem P_typed : HasType₂ [tcap] [true] P tcap := by
  unfold P
  refine .store (n := 0) rfl rfl .int .int ?_
  refine .load (n := 0) rfl rfl .int ?_
  refine .retCap (n := 1) rfl ⟨rfl, ?_⟩
  intro m hm
  rcases m with _ | _ | _ | m <;> simp at hm ⊢

def σ0 : Store := ⟨Finmap.singleton (β := fun _ : Int => Int) 0 5, Finmap.singleton (β := fun _ : Int => Nat) 0 1⟩

theorem R0 : σ0.R.lookup 0 = some 1 := by simp [σ0]
theorem H0 : σ0.H.lookup 0 = some 5 := by simp [σ0]
theorem R_inv {p : Int} {n : Nat} (h : σ0.R.lookup p = some n) : p = 0 ∧ n = 1 := by
  by_cases hp : p = 0
  · subst hp; rw [R0] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · have : σ0.R.lookup p = none := Finmap.lookup_eq_none.mpr (by simp [σ0, Finmap.mem_singleton, hp])
    rw [this] at h; cases h

theorem wf0 : σ0.WF where
  pos := fun p n h => by obtain ⟨-, rfl⟩ := R_inv h; decide
  disj := fun p q n m hp hq hne => by
    obtain ⟨rfl, -⟩ := R_inv hp; obtain ⟨rfl, -⟩ := R_inv hq; exact absurd rfl hne
  domH := fun a => by
    constructor
    · intro h
      have ha : a = 0 := by simpa [σ0, Finmap.mem_singleton] using h
      subst ha; exact ⟨0, 1, R0, by simp [Store.InRegion]⟩
    · rintro ⟨p, n, hp, hin⟩
      obtain ⟨rfl, rfl⟩ := R_inv hp
      have ha : a = 0 := by simp [Store.InRegion] at hin; omega
      subst ha; simp [σ0, Finmap.mem_singleton]

def lay0 : Int → W := fun _ => 0x20000

theorem layout0 : Layout σ0 lay0 where
  wf := wf0
  fits := fun p n h => by obtain ⟨rfl, rfl⟩ := R_inv h; decide
  disj := fun p q n m hp hq hne => by
    obtain ⟨rfl, -⟩ := R_inv hp; obtain ⟨rfl, -⟩ := R_inv hq; exact absurd rfl hne
  cells := fun p n h i hi => by
    obtain ⟨rfl, rfl⟩ := R_inv h
    have hi0 : i = 0 := by omega
    subst hi0; exact ⟨5, by simpa using H0, by decide⟩

def wm0 : WMem := fun _ => BitVec.ofInt 64 5

theorem memrel0 : MemRel lay0 σ0 wm0 := by
  intro p n h i hi v hv
  obtain ⟨rfl, rfl⟩ := R_inv h
  have hi0 : i = 0 := by omega
  subst hi0
  have hv' : σ0.H.lookup 0 = some v := by simpa using hv
  rw [H0] at hv'; cases hv'; rfl

abbrev vs0 : List Atom₂ := [.const (.cap 0)]
def ρw0 : List W := [lay0 0, BitVec.ofNat 64 1]

theorem envrel0 {T : Table} : EnvRel T lay0 σ0 [tcap] (vs0.map valOf) ρw0 := by
  have h := EnvRel.cons (T := T) (lay := lay0) (Γ := []) (ρ := []) (ρw := []) (VRel.cap (T := T) (lay := lay0) R0) .nil
  simpa [ρw0, valOf, tcap] using h

theorem good0 : Good vs0 := by
  intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact ⟨rfl, rfl, rfl⟩

theorem P_wfB : Tm.wfB [tcap].length P = true := by decide
theorem P_fnOk : Tm.fnOk P = true := by decide
theorem P_ok2 : Tm.ok2 P = true := by decide
theorem P_T : (lower2T [tcap] P []).2.length < 2 ^ 64 := by decide
theorem P_tbl : (lower2T [tcap] P []).2 = [] := by decide

/-! ## Theorems 4 and 2 (word level), every premise discharged. -/
def w4 := compile_refines (lay := lay0) (σ := σ0) (m := wm0) [tcap] [true] P tcap vs0 ρw0 P_typed P_wfB P_fnOk P_ok2 rfl good0
  P_T envrel0 layout0 memrel0
def w2 := s2_refines (lay := lay0) (σ := σ0) (m := wm0) [tcap] [true] P tcap (vs0.map valOf) ρw0 P_typed P_wfB P_fnOk P_ok2
  P_T envrel0 layout0 memrel0

/-! ## Theorem 1, at the closed instantiated program. -/
def Pc : Tm₂ := instL 0 vs0 P
theorem Pc_ok : Fragment.ok Pc = true := by decide
def w1 := s1_refines Pc Pc_ok σ0

theorem src_fin : (run₂ 5 (Pc, σ0)).1 = .ret (.const (.cap 0)) := by first | rfl | decide
theorem src_steps : Steps₂ (Pc, σ0) (.ret (.const (.cap 0)), (run₂ 5 (Pc, σ0)).2) :=
  Eq.mp (congrArg (Steps₂ (Pc, σ0)) (Prod.ext src_fin rfl)) (run₂_steps 5 (Pc, σ0))

/-- S1's main clause at the witness: the IR run FINISHES with the capability. -/
theorem s1_main : ∃ n, IRN n (.run (lowerT Pc) [] [], σ0) (.done (valOf (.const (.cap 0))), (run₂ 5 (Pc, σ0)).2) :=
  w1.2.1 _ _ _ src_steps rfl

/-! ## The word run, by computation: DONE with the capability's two words, and the stored 9 in the cell. -/
abbrev T0 : Table := (lower2T [tcap] P []).2
abbrev main0 : WCode := (lower2T [tcap] P []).1

theorem word_run : ∃ k m', WN T0 k (.run main0 ρw0 [], wm0) (.done ρw0, m') ∧ m' 0x20000 = 9 := by
  exact ⟨_, _, WN.step rfl (WN.step rfl (WN.step rfl (WN.refl _))), by first | rfl | decide +kernel | simp⟩

/-! ## The machine side. -/
def il : X86.Op → Nat := fun _ => 1
def base0 : W := 0x1000
def C0 : Ctx3 := ctxOf il T0 main0 base0
def p0 : Program := lower3 il T0 main0 base0
def L0 : Lay3 :=
  { envLo := 0x30000, envTop := 0x31000, env0 := 0x30800, stkLo := 0x40000, rsp0 := 0x40800, ret0 := 0x50000,
    buf := 0x60000, bufN := 16, cb := 0x70000,
    stubRet := base0 + BitVec.ofNat 64 (bytes C0 (stubHead C0)), live := VIRBridge.Live σ0 lay0 }

theorem live_eq {a : W} (h : VIRBridge.Live σ0 lay0 a) : a = 0x20000 := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := R_inv hp
  have hi0 : i = 0 := by omega
  subst hi0; decide

macro "dj" : tactic => `(tactic| (
  intro a h1 h2
  simp only [inEnv, inStk, inBuf, inCb, inLive, Region, L0] at h1 h2
  first
  | bv_omega
  | (obtain ⟨i, hi, rfl⟩ := h2; bv_omega)
  | (obtain ⟨i, hi, rfl⟩ := h1; obtain ⟨j, hj, e⟩ := h2; bv_omega)
  | (obtain ⟨c, hc, i, hi, rfl⟩ := h2; have hc' := live_eq hc; subst hc'; bv_omega)
  | (obtain ⟨c, hc, i, hi, rfl⟩ := h2; have hc' := live_eq hc; subst hc'; obtain ⟨j, hj, e⟩ := h1; bv_omega)))

theorem ok0 : L0.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by dj
  env_buf := by dj
  env_cb := by dj
  env_live := by dj
  stk_buf := by dj
  stk_cb := by dj
  stk_live := by dj
  buf_cb := by dj
  buf_live := by dj
  cb_live := by dj
  live_sep := VIRBridge.sep_of_layout layout0

theorem asm_addr (C : Ctx3) : ∀ (l : List AI) (pc : W) (q : W × Instr), q ∈ asm C pc l →
    ∃ k, k ≤ bytes C l ∧ q.1 = pc + BitVec.ofNat 64 k
  | [], _, q, h => by simp [asm] at h
  | i :: is, pc, q, h => by
    simp only [asm, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨k, hk, e⟩ := asm_addr C is _ q h
      refine ⟨AI.size C i + k, by rw [bytes_cons]; omega, ?_⟩
      rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bytes0 : bytes C0 (allCode C0 T0 main0) ≤ 12000 := by decide +kernel
theorem hb0 : bytes C0 (allCode C0 T0 main0) < 2 ^ 64 := lt_of_le_of_lt bytes0 (by decide)

theorem canon_lt (v : W) (h : v.toNat < 2 ^ 47) : canonical v = true := by
  have h0 : v >>> 47 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
  simp [canonical, h0]

theorem hcanon0 : ∀ a i, p0.at? a = some i → canonical a = true := by
  intro a i h
  simp only [Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, -⟩ := h
  have hm : q ∈ asm C0 base0 (allCode C0 T0 main0) := List.mem_of_find?_eq_some hq
  have he : q.1 = a := by simpa using List.find?_some hq
  obtain ⟨k, hk, e⟩ := asm_addr C0 _ base0 q hm
  have hbl := bytes0
  apply canon_lt
  have h47 : (2 : Nat) ^ 47 = 140737488355328 := by decide
  rw [← he, e, h47]
  simp only [base0]; bv_omega

def mem0 : Mem :=
  (((((Mem.empty.writeN 0x40800 0x50000 8).writeN (0x70000 + 16) 0x30000 8).writeN (0x70000 + 24) 0x40000 8).writeN
    0x20000 5 8).writeN 0x30800 0x20000 8).writeN (0x30800 + 8) 1 8

def s0 : Cpu :=
  { regs := { r14 := 0x60000, rbx := 0x70000, r12 := 0x30800, rsp := 0x40800 }, rip := 0x1000, mem := mem0 }

theorem dc0 : DriverCall L0 ρw0 wm0 s0 where
  stopped := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide
  cb16 := by decide
  cb24 := by decide
  rep := fun a h => by have ha := live_eq h; subst ha; decide
  words := fun j h => by
    have hj : j = 0 ∨ j = 1 := by simp [ρw0] at h; omega
    rcases hj with rfl | rfl
    · show s0.mem.readN _ 8 = lay0 0; decide +kernel
    · show s0.mem.readN _ 8 = BitVec.ofNat 64 1; decide +kernel
  hi := by decide
  stk := by decide

theorem need_main : needW main0 ≤ L0.bufN := by decide
theorem need_tbl : ∀ x ∈ T0, needW x.2 ≤ L0.bufN := by
  intro x hx; rw [show T0 = [] from P_tbl] at hx; cases hx
theorem retc0 : canonical L0.ret0 = true := by decide
theorem frag3 : Fragment3.ok il T0 main0 base0 16 = true := by
  have h := hb0; have h2 := P_T; have h3 := need_main; have h4 := need_tbl
  simp only [Fragment3.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h, h2⟩, h3⟩, h4⟩

/-! ## Theorem 5, every premise discharged: a closed term. -/
def w5 := S3.compile_x86 (lay := lay0) (σ := σ0) (m := wm0) [tcap] [true] P tcap vs0 ρw0 P_typed P_wfB P_fnOk P_ok2 rfl good0
  P_T envrel0 layout0 memrel0 (ilen := il) (base := base0) (C := C0) (p := p0) (L := L0) rfl rfl (fun _ => Nat.le_refl 1)
  hb0 need_main need_tbl ok0 hcanon0 retc0 rfl (s := s0) dc0 rfl (fun _ h => h)

/-! ## Theorem 3, every premise discharged, and its MAIN disjunct: the machine returns DONE, RES excluded. -/
theorem s3_done : ∃ k m' mm, WN T0 k (.run main0 ρw0 [], wm0) (.done ρw0, m') ∧ m' 0x20000 = 9 ∧ k + 3 ≤ mm ∧
    R3 C0 p0 L0 (.done ρw0, m') (runP p0 mm s0) := by
  obtain ⟨k, m', hrun, hval⟩ := word_run
  have h0 := s2_init (lay := lay0) (σ := σ0) (m := wm0) [tcap] [true] P tcap (vs0.map valOf) ρw0 P_typed P_wfB P_fnOk P_ok2
    envrel0 layout0 memrel0
  obtain ⟨mm, h | ⟨Wr, Wr', j, hj, -, hwhy, -, -⟩⟩ :=
    s3_refines_from_s2 (ilen := il) (tbl := T0) (main := main0) (base := base0) (C := C0) (p := p0) (L := L0) rfl rfl
      (fun _ => Nat.le_refl 1) hb0 P_T need_main need_tbl ok0 hcanon0 retc0 rfl (s := s0) dc0 rfl h0 (fun _ h => h) hrun
  · exact ⟨k, m', mm, hrun, hval, h.1, h.2⟩
  · exfalso
    rw [show T0 = [] from P_tbl] at hj
    exact resWhy_false hj (by decide) (by decide) hwhy

/-- What DONE means at the machine for the witness: returned with STATUS = DONE, r13 = 2, the capability's two words at BUF,
    and the live cell's 8 bytes hold the stored 9. -/
theorem s3_done_read : ∃ mm, Returned L0 stDone (runP p0 mm s0) ∧ (runP p0 mm s0).regs.get .r13 = 2 ∧
    WordsAt (runP p0 mm s0).mem L0.buf ρw0 ∧ rd (runP p0 mm s0).mem 0x20000 = 9 := by
  obtain ⟨k, m', mm, -, hval, -, hR, hcm, h13, hw⟩ := s3_done
  refine ⟨mm, hR, by simpa [ρw0] using h13, hw, ?_⟩
  have := hcm.2.2.2 0x20000 ⟨0, 1, 0, R0, by decide, by decide⟩
  simp only [rd]; rw [this, hval]

/-- Theorem 5's clause (1) at the witness, with RES excluded: what is left is R3 at DONE-with-VRel or at OVF. -/
theorem w5_clause1 : ∃ mm W', R3 C0 p0 L0 W' (runP p0 mm s0) ∧
    ((∃ ws m', W' = (.done ws, m') ∧ VRel T0 lay0 (run₂ 5 (Pc, σ0)).2 tcap (valOf (.const (.cap 0))) ws) ∨ W'.1 = .ovf) := by
  obtain ⟨mm, ⟨W', h⟩ | ⟨j, Wr, hj, hwhy, -⟩⟩ := w5.1 _ _ _ src_steps rfl
  · exact ⟨mm, W', h⟩
  · exfalso
    rw [P_tbl] at hj
    exact resWhy_false hj (by decide) (by decide) hwhy

/-! ## K8 (a): the planted contradiction IS derivable (the instrument can see vacuity). -/
example {L : Lay3} {main : WCode} (hNm : needW main ≤ L.bufN) (hplant : L.bufN < needW main) : False := by omega

end D

#print axioms D.w1
#print axioms D.w2
#print axioms D.w4
#print axioms D.w5
#print axioms D.s1_main
#print axioms D.word_run
#print axioms D.s3_done
#print axioms D.s3_done_read
#print axioms D.w5_clause1
#print axioms D.frag3
#print axioms VIRC.s1_refines
#print axioms VIRC.s2_refines
#print axioms S3.s3_refines_from_s2
#print axioms VIRC.compile_refines
#print axioms S3.compile_x86
#check @D.w5
#eval S3.needW D.main0
#eval (S3.allCode D.C0 D.T0 D.main0).length
#eval S3.bytes D.C0 (S3.allCode D.C0 D.T0 D.main0)
#eval (S3.envM D.main0 2, S3.frD D.main0)

section probe
open D
#reduce D.main0
example : ∃ s', stepW D.T0 (.run D.main0 D.ρw0 [], D.wm0) = some s' := ⟨_, rfl⟩
example : (stepW D.T0 (.run D.main0 D.ρw0 [], D.wm0)).isSome = true := by decide +kernel
set_option maxRecDepth 10000000 in
example : (allCode D.C0 D.T0 D.main0).length ≤ 2000 := by decide +kernel
example : (allCode D.C0 D.T0 D.main0).length ≤ 2000 := Nat.le_of_ble_eq_true (by rfl)
example : (allCode D.C0 D.T0 D.main0).length = 67 := by rfl
example : (gen D.C0 0 D.main0).length ≤ 2000 := by decide +kernel
example : (entryStub 0).length ≤ 2000 := by decide +kernel
end probe
#eval (List.range 120).filterMap (fun n => let s := X86.runP D.p0 n D.s0; if s.rip == 0x50000 || n == 119 then some (n, s.stopped, (S3.rd s.mem 0x70000).toNat, (s.regs.get .r13).toNat, (S3.rd s.mem 0x20000).toNat, (S3.rd s.mem 0x60000).toNat, (S3.rd s.mem 0x60008).toNat, s.rip.toNat) else none)

namespace D
set_option maxRecDepth 100000
/-! ## A second axis: the x86 model RUN on the compiled code (kernel evaluation, no simulation theorem used). -/
theorem mach_done : (runP p0 55 s0).stopped = false ∧ (runP p0 55 s0).rip = L0.ret0 ∧ rd (runP p0 55 s0).mem L0.cb = stDone ∧
    (runP p0 55 s0).regs.get .r13 = 2 ∧ rd (runP p0 55 s0).mem 0x20000 = 9 ∧ rd (runP p0 55 s0).mem L0.buf = 0x20000 ∧
    rd (runP p0 55 s0).mem (L0.buf + 8) = 1 := by decide +kernel
theorem mach_only : ∀ n, n < 57 → (runP p0 n s0).stopped = false → (runP p0 n s0).rip = L0.ret0 → n = 55 := by
  decide +kernel
theorem mach_stop : (runP p0 56 s0).stopped = true := by decide +kernel

/-- No step of the machine run is at the driver's return point with STATUS ≠ DONE: OVF, FAULT and RES are all excluded. -/
theorem mach_ret_done {mm : Nat} {code : W} (h : Returned L0 code (runP p0 mm s0)) : mm = 55 ∧ code = stDone := by
  obtain ⟨hs, hr, -, hc⟩ := h
  by_cases hlt : mm < 57
  · have e := mach_only mm hlt hs hr
    subst e
    exact ⟨rfl, by rw [← hc]; exact mach_done.2.2.1⟩
  · exfalso
    have e : mm = 56 + (mm - 56) := by omega
    rw [e, runP_add, runP_stopped _ _ _ mach_stop, mach_stop] at hs
    cases hs

/-- **Theorem 5, clause (1), at the witness: the MAIN disjunct.** The machine state the clause yields is R3-related to a DONE
    word state whose words are VRel-related to the source result; the OVF and RES escapes are both refuted. -/
theorem w5_main : ∃ mm ws m', R3 C0 p0 L0 (.done ws, m') (runP p0 mm s0) ∧
    VRel T0 lay0 (run₂ 5 (Pc, σ0)).2 tcap (valOf (.const (.cap 0))) ws := by
  obtain ⟨mm, W', hR, h | h⟩ := w5_clause1
  · obtain ⟨ws, m', rfl, hv⟩ := h
    exact ⟨mm, ws, m', hR, hv⟩
  · exfalso
    obtain ⟨st, wm⟩ := W'
    simp only at h; subst h
    have := (mach_ret_done hR.1).2
    exact absurd this (by decide)

/-- Theorem 5, clause (2), is VACUOUSLY met at this witness's store (its run does not fault); a faulting witness is `Pf` below. -/
theorem ok_not_trivial : ¬ ({ L0 with buf := 0x20000 } : Lay3).Ok := fun h =>
  h.buf_live 0x20000 ⟨0, by decide, by decide⟩ ⟨0x20000, ⟨0, 1, 0, R0, by decide, by decide⟩, 0, by decide, by decide⟩

end D
#print axioms D.mach_done
#print axioms D.mach_ret_done
#print axioms D.w5_main
#print axioms D.ok_not_trivial

/-! ## E-C2's witness (vir, 154th head): ONE program containing lower3's code AND the driver loop, and drv_iterS applied. -/
namespace D
set_option maxRecDepth 100000

def H1 : W := 0x4FFFB                                  -- L0.ret0 = 0x50000 = H1 + 5, so L0 itself serves
def X1 : W := 0x5F000
abbrev loop1 : List AI := loopCode base0 L0.env0 X1 H1
def P1 : Program := { code := p0.code ++ asm C0 H1 loop1 }

theorem hret1 : L0.ret0 = H1 + 5 := by decide
theorem bytes_loop1 : bytes C0 loop1 < 2 ^ 64 := by decide +kernel

/-- The two placements share no address (decided over the concrete lists). -/
theorem disj1 : (p0.code.all fun q => (asm C0 H1 loop1).all fun r => q.1 != r.1) = true := by decide +kernel

theorem hsub1 : ∀ a i, p0.at? a = some i → P1.at? a = some i := by
  intro a i h
  simp only [Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, hqi⟩ := h
  simp [Program.at?, P1, List.find?_append, hq, hqi]

theorem hsub2 : ∀ a i, ({ code := asm C0 H1 loop1 } : Program).at? a = some i → P1.at? a = some i := by
  intro a i h
  simp only [Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, hri⟩ := h
  have hrm : r ∈ asm C0 H1 loop1 := List.mem_of_find?_eq_some hr
  have hra : r.1 = a := by simpa using List.find?_some hr
  have hnone : p0.code.find? (fun q => q.1 == a) = none := by
    rw [List.find?_eq_none]
    intro q hq
    have h1 := List.all_eq_true.mp disj1 q hq
    have h2 := List.all_eq_true.mp h1 r hrm
    simp only [bne_iff_ne, ne_eq] at h2
    simp only [beq_iff_eq]
    rw [← hra]
    exact h2
  simp [Program.at?, P1, List.find?_append, hnone, hr, hri]

theorem hcode1 : CodeAt C0 P1 H1 loop1 :=
  codeAt_sub hsub2 (codeAt_asm (fun _ => Nat.le_refl 1) H1 loop1 bytes_loop1)

theorem canon_all1 : (P1.code.all fun q => canonical q.1) = true := by decide +kernel

theorem hcanon1 : ∀ a i, P1.at? a = some i → canonical a = true := by
  intro a i h
  simp only [Program.at?, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, -⟩ := h
  have he : q.1 = a := by simpa using List.find?_some hq
  rw [← he]
  exact List.all_eq_true.mp canon_all1 q (List.mem_of_find?_eq_some hq)

/-- The machine at the loop head: D's DriverCall state before its `call` (rip = H1, rsp = rsp0 + 8), same memory. -/
def s1 : Cpu :=
  { regs := { r14 := 0x60000, rbx := 0x70000, r12 := 0x30800, rsp := 0x40808 }, rip := 0x4FFFB, mem := mem0 }

theorem ah1 : AtHead L0 H1 ρw0 wm0 s1 where
  stopped := rfl
  rip := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := by decide
  cb16 := by decide
  cb24 := by decide
  rep := fun a h => by have ha := live_eq h; subst ha; decide
  words := fun j h => by
    have hj : j = 0 ∨ j = 1 := by simp [ρw0] at h; omega
    rcases hj with rfl | rfl
    · show s1.mem.readN _ 8 = lay0 0; decide +kernel
    · show s1.mem.readN _ 8 = BitVec.ofNat 64 1; decide +kernel
  hi := by decide
  stk := by decide

/-- **E-C2 witness.** `drv_iterS` with EVERY premise discharged at one closed program that contains lower3's code and the
    driver loop: the containment form has an inhabitant (the old equality form had none). -/
def wdrv := S3.drv_iterS P P_typed P_wfB P_fnOk P_ok2 P_T (p := 0) (σ := σ0) src_steps (lay := lay0) (m := wm0)
  (ρw := ρw0) envrel0 layout0 memrel0 (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0) (H := H1) (X := X1)
  rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide) (by decide)
  (by decide) hret1 (by decide) (by decide) (fun _ h => h) ah1
end D
#print axioms D.hcode1
#print axioms D.wdrv

namespace K5c
open VIRL1 VIRL2 VIRC

/-! ## The Bool check -/
def cInR : Option Atom₂ → Bool
  | some (.const (.int n)) => inRange n
  | _ => true

mutual
def aInR : Atom₂ → Bool
  | .prim p as => aInRL as && cInR (Atom.eval (.prim p as))
  | .pair a b => aInR a && aInR b
  | .fst a => aInR a
  | .snd a => aInR a
  | .inl _ a => aInR a
  | .inr _ a => aInR a
  | _ => true
def aInRL : List Atom₂ → Bool
  | [] => true
  | a :: as => aInR a && aInRL as
end

def headB : Tm₂ → Bool
  | .ret a => aInR a
  | .letE _ e₁ _ => headB e₁
  | .letOp _ as _ _ => aInRL as
  | .app a₁ a₂ => aInR a₁ && aInR a₂
  | .ite a _ _ => aInR a
  | .case a _ _ => aInR a

theorem cInR_sound {o : Option Atom₂} (h : cInR o = true) : ∀ v, o = some v → Atom.inR₂ v := by
  intro v hv; subst hv
  cases v with
  | const c => cases c <;> simp_all [cInR, Atom.inR₂]
  | _ => simp [Atom.inR₂]

mutual
theorem aInR_sound : ∀ (a : Atom₂), aInR a = true → Atom.InR₂ a
  | .var _, _ => trivial
  | .const _, _ => trivial
  | .lam _ _, _ => trivial
  | .fix _ _ _, _ => trivial
  | .prim p as, h => by
      simp only [aInR, Bool.and_eq_true] at h
      exact ⟨aInRL_sound as h.1, cInR_sound h.2⟩
  | .pair a b, h => by
      simp only [aInR, Bool.and_eq_true] at h
      exact ⟨aInR_sound a h.1, aInR_sound b h.2⟩
  | .fst a, h => aInR_sound a (by simpa [aInR] using h)
  | .snd a, h => aInR_sound a (by simpa [aInR] using h)
  | .inl _ a, h => aInR_sound a (by simpa [aInR] using h)
  | .inr _ a, h => aInR_sound a (by simpa [aInR] using h)
theorem aInRL_sound : ∀ (as : List Atom₂), aInRL as = true → Atom.InRL₂ as
  | [], _ => trivial
  | a :: as, h => by
      simp only [aInRL, Bool.and_eq_true] at h
      exact ⟨aInR_sound a h.1, aInRL_sound as h.2⟩
end

theorem headB_sound : ∀ (t : Tm₂), headB t = true → Tm.HeadInR t
  | .ret a, h => aInR_sound a h
  | .letE _ e₁ _, h => headB_sound e₁ h
  | .letOp _ as _ _, h => aInRL_sound as h
  | .app a₁ a₂, h => by
      simp only [headB, Bool.and_eq_true] at h
      exact ⟨aInR_sound a₁ h.1, aInR_sound a₂ h.2⟩
  | .ite a _ _, h => aInR_sound a h
  | .case a _ _, h => aInR_sound a h

/-! ## The checked runner -/
def stepFn₂C (t : Tm₂) (σ : Store) : Option Config := if headB t then stepFn₂ t σ else none

def run₂C : Nat → Config → Config
  | 0, c => c
  | n + 1, c => match stepFn₂C c.1 c.2 with
    | some c' => run₂C n c'
    | none => c

/-- A `ret` whose atom is in range is in range from there on: it has no step. -/
theorem srcInRange_ret {a : Atom₂} {σ : Store} (ha : Atom.InR₂ a) : SrcInRange (.ret a, σ) := by
  intro S hS
  cases hS with
  | refl => exact ha
  | step h _ => exact absurd h no_step_ret

/-- **The generic lemma.** If the configuration where a checked run stops is in range from there on, so is its start. -/
theorem srcInRange_runC : ∀ (k : Nat) (c : Config), SrcInRange (run₂C k c) → SrcInRange c
  | 0, _, h => h
  | k + 1, c, h => by
      simp only [run₂C] at h
      cases hc : stepFn₂C c.1 c.2 with
      | none => rw [hc] at h; exact h
      | some c' =>
        rw [hc] at h
        have ih := srcInRange_runC k c' h
        simp only [stepFn₂C] at hc
        split at hc
        · rename_i hb
          have hst : Step₂ c c' := stepFn₂_sound hc
          intro S hS
          cases hS with
          | refl => exact headB_sound _ hb
          | step h₁ h₂ =>
            rename_i c''
            have := step₂_det h₁ hst; subst this
            exact ih S h₂
        · cases hc


/-- One checked step at a time: the proof term of a walk built from this is a chain, never a 40-deep nested `match` (the
nested form overflows the kernel: k5p-004/005, probes 001–003). -/
theorem srcInRange_step {c : Config} (hb : headB c.1 = true) (hs : (stepFn₂ c.1 c.2).isSome = true)
    (h : SrcInRange ((stepFn₂ c.1 c.2).getD c)) : SrcInRange c := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hs
  rw [hc'] at h
  refine srcInRange_runC 1 c ?_
  simp only [run₂C, stepFn₂C, hb, if_true, hc']
  exact h

/-- The range fact as a conditional rewrite: a trace's `simp (disch := omega)` discharges it from the bounds in context. -/
theorem inRange_eq {x : Int} (h1 : -9223372036854775808 ≤ x) (h2 : x < 9223372036854775808) : inRange x = true := by
  simp only [inRange, decide_eq_true_eq]; exact ⟨h1, h2⟩

/-- The form a mode trace takes: a checked run that reaches `ret ⟨p⟩`. -/
theorem srcInRange_of_runC {k : Nat} {c : Config} {p : Int} {σ' : Store}
    (h : run₂C k c = (.ret (.const (.cap p)), σ')) : SrcInRange c :=
  srcInRange_runC k c (by rw [h]; exact srcInRange_ret trivial)
end K5c

/-! ## Owed (b), in part: drv_iter_RS, drv_iter_NS and driver_x86_RS at wdrv's closed program. The checked runner above
    is k5's generic block (k5/K5/Checked.lean at 1cc677e), copied: s3 does not require k5. -/
namespace D
set_option maxRecDepth 100000

/-- `SrcInRange` at D's source configuration, from the 5-step CHECKED run (k5's `srcInRange_of_runC`). -/
theorem hsrc0 : SrcInRange (instL 0 vs0 P, σ0) :=
  K5c.srcInRange_of_runC (k := 5) (p := 0) (σ' := (K5c.run₂C 5 (Pc, σ0)).2) (Prod.ext (by first | rfl | decide) rfl)

/-- **drv_iter_RS witness.** wdrv's arguments, unchanged. -/
def wdrvR := S3.drv_iter_RS P P_typed P_wfB P_fnOk P_ok2 P_T (p := 0) (σ := σ0) src_steps (lay := lay0) (m := wm0)
  (ρw := ρw0) envrel0 layout0 memrel0 (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0) (H := H1) (X := X1)
  rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide) (by decide)
  (by decide) hret1 (by decide) (by decide) (fun _ h => h) ah1

/-- **drv_iter_NS witness.** wdrv's arguments with `hsrc0` after the source run. -/
def wdrvN := S3.drv_iter_NS P P_typed P_wfB P_fnOk P_ok2 P_T (p := 0) (σ := σ0) src_steps hsrc0 (lay := lay0) (m := wm0)
  (ρw := ρw0) envrel0 layout0 memrel0 (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0) (H := H1) (X := X1)
  rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide) (by decide)
  (by decide) hret1 (by decide) (by decide) (fun _ h => h) ah1

/-- **driver_x86_RS witness.** wdrv's S3 premises; ONE call of the iteration; the start store's live set. -/
def wdrvXR := S3.driver_x86_RS P P_typed P_wfB P_fnOk P_ok2 P_T (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0) (H := H1) (X := X1)
  rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide) (by decide)
  (by decide) hret1 (by decide) (by decide) 
  (IterRel.succ src_steps (IterRel.zero _)) (fun _ h => h) envrel0 layout0 memrel0 ah1
end D
#print axioms D.hsrc0
#print axioms D.wdrvR
#print axioms D.wdrvN
#print axioms D.wdrvXR

/-! ## Owed (b): `driver_x86S` at wdrv's closed program. Its live premise ranges over EVERY iterate's store. D's program stores
    the constant 9 into cell 0 and returns, so every iterate is σ0 or σ1 (the run from σ1 is decided to end at σ1), and σ1's
    region map is σ0's (decided). Runs ending at `ret` end at one store (`den₂_of_steps`: the meaning is a function). -/
namespace D
set_option maxRecDepth 100000

/-- Two ⟶₂ runs of one configuration that both reach `ret` of a value reach the same store. -/
theorem ret_store_unique {c : Config} {a b v w : Atom₂} {σ₁ σ₂ : Store} (h₁ : Steps₂ c (.ret a, σ₁)) (ha : a.eval = some v)
    (h₂ : Steps₂ c (.ret b, σ₂)) (hb : b.eval = some w) : σ₁ = σ₂ := by
  have e := (den₂_of_steps h₁ ha).symm.trans (den₂_of_steps h₂ hb)
  exact (Prod.mk.inj (Part.some_inj.mp e)).2

def σ1 : Store := (run₂ 5 (Pc, σ0)).2

theorem fin1 : (run₂ 5 (Pc, σ1)).1 = .ret (.const (.cap 0)) := by first | rfl | decide
theorem idem1 : (run₂ 5 (Pc, σ1)).2 = σ1 := by first | rfl | decide
theorem R1 : σ1.R = σ0.R := by first | rfl | decide

theorem steps1 : Steps₂ (Pc, σ1) (.ret (.const (.cap 0)), σ1) := by
  have h := run₂_steps 5 (Pc, σ1)
  rw [show run₂ 5 (Pc, σ1) = (.ret (.const (.cap 0)), σ1) from Prod.ext fin1 idem1] at h
  exact h

/-- Every iterate of D's program from σ0 is σ0 or σ1. -/
theorem iter_two : ∀ {i : Nat} {σ σ'' : Store}, IterRel P 0 i σ σ'' → (σ = σ0 ∨ σ = σ1) → (σ'' = σ0 ∨ σ'' = σ1) := by
  intro i σ σ'' h
  induction h with
  | zero σ => exact id
  | succ hs _ ih =>
    rename_i σa σb σc
    intro hσ
    apply ih
    right
    rcases hσ with rfl | rfl
    · exact ret_store_unique hs rfl src_steps rfl
    · exact ret_store_unique hs rfl steps1 rfl

/-- `driver_x86S`'s live premise at the closed program: every iterate's live cells are L0's. -/
theorem hlive_all : ∀ i σ'', IterRel P 0 i σ0 σ'' → ∀ a, VIRBridge.Live σ'' lay0 a → L0.live a := by
  intro i σ'' h a ha
  rcases iter_two h (Or.inl rfl) with rfl | rfl
  · exact ha
  · exact live_of_R R1 a ha

/-- **driver_x86S witness.** wdrv's S3 premises; ONE call of the iteration; the live set of EVERY iterate. -/
def wdrvX := S3.driver_x86S P P_typed P_wfB P_fnOk P_ok2 P_T (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0)
  (H := H1) (X := X1) rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide)
  (by decide) (by decide) hret1 (by decide) (by decide) (IterRel.succ src_steps (IterRel.zero _)) hlive_all envrel0 layout0
  memrel0 ah1
end D
#print axioms D.iter_two
#print axioms D.wdrvX

/-! ## Row 666 (vir's 157th head): the TIED driver forms (S3/TiedDrv.lean) at wdrv's closed program, and their MAIN sides. The
    untied forms' exits are stated without a tie, so their witnesses above show non-vacuity only; through the tie each lands on the
    main side, its RES exit refuted by `resWhy_false`. -/
namespace D
set_option maxRecDepth 100000

/-- `SrcInRange` at σ1, from the 5-step CHECKED run (hsrc0's text at σ1). -/
theorem hsrc1 : SrcInRange (instL 0 vs0 P, σ1) :=
  K5c.srcInRange_of_runC (k := 5) (p := 0) (σ' := (K5c.run₂C 5 (Pc, σ1)).2) (Prod.ext (by first | rfl | decide) rfl)

/-- `SrcInRange` at EVERY iterate's source configuration: every iterate is σ0 or σ1 (`iter_two`, as `hlive_all`). -/
theorem hsrc_all : ∀ i σ'', IterRel P 0 i σ0 σ'' → SrcInRange (instL 0 [(Atom.const (.cap 0) : Atom₂)] P, σ'') := by
  intro i σ'' h
  rcases iter_two h (Or.inl rfl) with rfl | rfl
  · exact hsrc0
  · exact hsrc1

def wdrvNT := S3.drv_iter_tied_NS P P_typed P_wfB P_fnOk P_ok2 P_T (p := 0) (σ := σ0) src_steps hsrc0 (lay := lay0) (m := wm0)
  (ρw := ρw0) envrel0 layout0 memrel0 (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0) (H := H1) (X := X1)
  rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide) (by decide)
  (by decide) hret1 (by decide) (by decide) (fun _ h => h) ah1

/-- **drv_iter_tied_NS at the witness, its MAIN side** (it covers drv_iter_RS's witness too): the machine reaches the loop head
    again with the returned words, related at σ1, whose region map is σ0's. -/
theorem wdrvN_main : ∃ n ρw' m', AtHead L0 H1 ρw' m' (runP P1 n s1) ∧
    EnvRel T0 lay0 σ1 [tcap] (vs0.map valOf) ρw' ∧ Layout σ1 lay0 ∧ MemRel lay0 σ1 m' ∧ σ1.R = σ0.R := by
  obtain ⟨n, h | ⟨-, -, -, j, Wr, hj, hwhy⟩⟩ := wdrvNT
  · exact ⟨n, h⟩
  · exfalso
    rw [P_tbl] at hj
    exact resWhy_false hj (by decide) (by decide) hwhy

def wdrvXRT := S3.driver_x86_tied_RS P P_typed P_wfB P_fnOk P_ok2 P_T (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0) (H := H1) (X := X1)
  rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide) (by decide)
  (by decide) hret1 (by decide) (by decide) 
  (IterRel.succ src_steps (IterRel.zero _)) (fun _ h => h) hsrc_all envrel0 layout0 memrel0 ah1

/-- **driver_x86_tied_RS at the witness, its MAIN side:** after the one iteration the machine is at the loop head, its memory
    related at σ1. -/
theorem wdrvXR_main : ∃ n ρw' m', AtHead L0 H1 ρw' m' (runP P1 n s1) ∧ Layout σ1 lay0 ∧ MemRel lay0 σ1 m' := by
  obtain ⟨n, h | ⟨-, -, -, -, -, -, σ'', ρw₀, m₀, j, Wr, he, hj, hwhy⟩⟩ := wdrvXRT
  · exact ⟨n, h⟩
  · exfalso
    rw [P_tbl] at hj
    exact resWhy_false hj (by rw [EnvRel.length he]; decide) (by decide) hwhy

def wdrvXT := S3.driver_x86_tiedS P P_typed P_wfB P_fnOk P_ok2 P_T (ilen := il) (base := base0) (C := C0) (P := P1) (L := L0)
  (H := H1) (X := X1) rfl hsub1 (fun _ => Nat.le_refl 1) hb0 need_main need_tbl ok0 hcanon1 retc0 rfl hcode1 (by decide)
  (by decide) (by decide) hret1 (by decide) (by decide) (IterRel.succ src_steps (IterRel.zero _)) hlive_all hsrc_all envrel0 layout0
  memrel0 ah1

/-- **driver_x86_tiedS at the witness, its MAIN side** (the live premise over every iterate): as wdrvXR_main. -/
theorem wdrvX_main : ∃ n ρw' m', AtHead L0 H1 ρw' m' (runP P1 n s1) ∧ Layout σ1 lay0 ∧ MemRel lay0 σ1 m' := by
  obtain ⟨n, h | ⟨-, -, -, -, -, -, σ'', ρw₀, m₀, j, Wr, he, hj, hwhy⟩⟩ := wdrvXT
  · exact ⟨n, h⟩
  · exfalso
    rw [P_tbl] at hj
    exact resWhy_false hj (by rw [EnvRel.length he]; decide) (by decide) hwhy
end D
#print axioms D.hsrc1
#print axioms D.hsrc_all
#print axioms D.wdrvN_main
#print axioms D.wdrvXR_main
#print axioms D.wdrvX_main
