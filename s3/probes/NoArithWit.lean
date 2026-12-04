import S3.Cross3
import VIRC.Driver
import VIRC.NoOvfSrc
import S3.ResFree
import S3.Fragment3
import VIRL2.Programs
import S3.NoArith
/- STATUS row 680, family W1: refuter D's closed configuration (as in TiedWit.lean, verbatim through w5) + the
   application of `S3.compile_x86_noarith`, which row 675's zero-check found applied nowhere. -/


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

/-! ## Row 680 W1: `S3.compile_x86_noarith`, every premise discharged: a closed term. -/
/-- P has no arithmetic (a store, a load, a return). -/
theorem P_noArith : S3.Tm.noArith P = true := by decide

def w5na := S3.compile_x86_noarith (lay := lay0) (σ := σ0) (m := wm0) [tcap] [true] P tcap vs0 ρw0 P_typed P_wfB P_fnOk P_ok2
  rfl good0 P_T envrel0 layout0 memrel0 (ilen := il) (base := base0) (C := C0) (p := p0) (L := L0) rfl rfl (fun _ => Nat.le_refl 1)
  hb0 need_main need_tbl ok0 hcanon0 retc0 rfl (s := s0) dc0 rfl (fun _ h => h) P_noArith

end D
#print axioms S3.compile_x86_noarith
#print axioms D.P_noArith
#print axioms D.w5na
