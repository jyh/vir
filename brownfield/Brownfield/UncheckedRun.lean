/-
  row 1104 (PREDICTIONS-CARES-HARM, CH2 and CH8): A RUN OF THE CODE WITHOUT INDEX CHECKS, LOADS AND STORES OUT OF THEIR BUFFERS AND ALL, FROM A RUN OF THE COMPILER'S WORD MACHINE. No program is named.
  - Part 1: `stepU`, a step of the word machine (`stepW`) whose load and store ask for no bound; a fault is no step.
  - Part 2: `okB`, a Boolean test of one word state: there is room, and each load and each store is at a LIVE address. `RoomOk` ties its numbers to a layout.
  - Part 3: `runU`, the steps under that test until the end, and `runU_sim`: the x86 code goes along and comes to the same end. So for a closed call the kernel runs the word machine, and the machine's end is a theorem.
  What it does NOT say: anything of a load or a store at an address that is not live (it makes `runU` stop with nothing).
-/
import S3.Place3
import Brownfield.UncheckedStore

namespace Brownfield.UR
open VIRC X86 S3

/-! ## 1. The step -/

/-- `stepW`, but a load and a store ask for no bound, and a fault is no step. -/
def stepU (tbl : Table) (W : WSt × WMem) : Option (WSt × WMem) :=
  match W with
  | (.run (.store off idx v c) ρ k, m) =>
    match ρ[off]?, ρ[off + 1]?, evalW ρ idx, evalW ρ v with
    | some base, some len, .ok [i], .ok [x] => some (.run c (base :: len :: ρ) k, Function.update m (cellAddr base i) x)
    | _, _, _, _ => none
  | (.run (.load off idx c) ρ k, m) =>
    match ρ[off]?, ρ[off + 1]?, evalW ρ idx with
    | some base, some _, .ok [i] => some (.run c (m (cellAddr base i) :: ρ) k, m)
    | _, _, _ => none
  | W => match stepW tbl W with
    | some (.fault, _) => none
    | r => r

/-! ## 2. The test -/

/-- A layout in numbers and tests: the bytes of ENV and STACK, the slots of BUF, the live addresses. -/
structure Room where
  env : Nat
  stk : Nat
  buf : Nat
  live : W → Bool

structure RoomOk (R : Room) (L : Lay3) : Prop where
  env : R.env ≤ L.env0.toNat - L.envLo.toNat
  stk : R.stk ≤ L.rsp0.toNat + 8 - L.stkLo.toNat
  buf : R.buf ≤ L.bufN
  live : ∀ a, R.live a = true → L.live a

/-- Room for the step from a state: in ENV with what the step puts there, and in STACK with one frame more. -/
def roomB (R : Room) (c : WCode) (ρ : List W) (k : List (WCode × List W)) : Bool :=
  Nat.ble (8 * (ρ.length + kSize k + grow c)) R.env && Nat.ble (16 * (k.length + 2) + 8) R.stk

/-- The rest, for each form of code. -/
def codeB (R : Room) (ρ : List W) : WCode → Bool
  | .ret o => Nat.ble (need o) R.buf
  | .letE _ _ => true
  | .load off idx _ => Nat.ble (need idx) R.buf && (match ρ[off]?, evalW ρ idx with | some b, .ok [i] => R.live (cellAddr b i) | _, _ => false)
  | .store off idx v _ => Nat.ble (need idx) R.buf && Nat.ble (1 + need v) R.buf && (match ρ[off]?, evalW ρ idx with | some b, .ok [i] => R.live (cellAddr b i) | _, _ => false)
  | .app f x => Nat.ble (need x + need f) R.buf && (match evalW ρ f with | .bad => false | _ => true)
  | .ite o _ _ => Nat.ble (need o) R.buf
  | .case o _ _ _ _ => Nat.ble (need o) R.buf
  | .mop q os _ => Nat.ble (needMop q os) R.buf && (match evalWL ρ os with | .ok xs => (match decWL q.args xs with | some cs => decide (cs.map encW = xs) | none => true) | _ => true)

theorem roomB_ok {R : Room} {L : Lay3} (hR : RoomOk R L) {c : WCode} {ρ : List W} {k : List (WCode × List W)} (h : roomB R c ρ k = true) :
    ¬ EnvOver L ρ k (grow c) ∧ ¬ StkOver L ((c, ρ) :: k) := by
  have h1 := hR.env
  have h2 := hR.stk
  simp only [roomB, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [EnvOver, StkOver, List.length_cons]
  omega

/-- Where the test says yes, the step's premise holds; a load and a store have their own theorems. -/
theorem codeB_ok {R : Room} {L : Lay3} (hR : RoomOk R L) {c : WCode} {ρ : List W} {k : List (WCode × List W)} (hc : ∀ off idx v c', c ≠ .store off idx v c') (hd : ∀ off idx c', c ≠ .load off idx c')
    (h : codeB R ρ c = true) :
    StepOk L (.run c ρ k) := by
  have hb := hR.buf
  cases c with
  | ret o =>
    simp only [codeB, Nat.ble_eq] at h
    exact Nat.le_trans h hb
  | letE c₁ c₂ => trivial
  | load off idx c' => exact absurd rfl (hd off idx c')
  | store off idx v c' => exact absurd rfl (hc off idx v c')
  | app f x =>
    simp only [codeB, Bool.and_eq_true, Nat.ble_eq] at h
    refine ⟨Nat.le_trans h.1 hb, fun h1 => ?_⟩
    have h5 := h.2
    rw [h1] at h5
    cases h5
  | ite o c₁ c₂ =>
    simp only [codeB, Nat.ble_eq] at h
    exact Nat.le_trans h hb
  | case o n₁ n₂ c₁ c₂ =>
    simp only [codeB, Nat.ble_eq] at h
    exact Nat.le_trans h hb
  | mop q os c =>
    simp only [codeB, Bool.and_eq_true, Nat.ble_eq] at h
    refine ⟨Nat.le_trans h.1 hb, fun xs cs h1 h2 => ?_⟩
    have h5 := h.2
    rw [h1] at h5
    simp only [h2] at h5
    exact of_decide_eq_true h5

/-! ## 3. The run -/

/-- One step under the test: the code without checks goes along. -/
theorem stepU_sim {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {tbl : Table} (hT : TblOk C p tbl) (hck : C.chk = false) {R : Room} (hR : RoomOk R L)
    {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem} {W' : WSt × WMem} {s : Cpu} (h3 : R3 C p L (.run c ρ k, m) s)
    (h1 : roomB R c ρ k = true) (h2 : codeB R ρ c = true) (hs : stepU tbl (.run c ρ k, m) = some W') : ∃ n, R3 C p L W' (runP p n s) := by
  obtain ⟨r1, r2⟩ := roomB_ok hR h1
  by_cases hc : ∃ off idx v c', c = .store off idx v c'
  · obtain ⟨off, idx, v, c', rfl⟩ := hc
    simp only [codeB, Bool.and_eq_true, Nat.ble_eq] at h2
    obtain ⟨⟨b1, b2⟩, b3⟩ := h2
    simp only [stepU] at hs
    split at hs
    · next base len i x hb hl hi hv =>
      obtain rfl := Option.some.inj hs
      rw [hb, hi] at b3
      obtain ⟨n, -, h | ⟨-, -, h⟩⟩ := sim_storeU E h3 (Nat.le_trans b1 hR.buf) (Nat.le_trans b2 hR.buf) hck hb hl hi hv (hR.live _ b3)
      · exact ⟨n, h⟩
      · exact absurd h r1
    · cases hs
  by_cases hd : ∃ off idx c', c = .load off idx c'
  · obtain ⟨off, idx, c', rfl⟩ := hd
    simp only [codeB, Bool.and_eq_true, Nat.ble_eq] at h2
    obtain ⟨b1, b3⟩ := h2
    simp only [stepU] at hs
    split at hs
    · next base len i hb hl hi =>
      obtain rfl := Option.some.inj hs
      rw [hb, hi] at b3
      obtain ⟨n, -, h | ⟨-, -, h⟩⟩ := sim_loadU E h3 (Nat.le_trans b1 hR.buf) hck hb hl hi (hR.live _ b3)
      · exact ⟨n, h⟩
      · exact absurd h r1
    · cases hs
  · have hc' : ∀ off idx v c', c ≠ .store off idx v c' := fun off idx v c' e => hc ⟨off, idx, v, c', e⟩
    have hd' : ∀ off idx c', c ≠ .load off idx c' := fun off idx c' e => hd ⟨off, idx, c', e⟩
    have hw : stepW tbl (.run c ρ k, m) = some W' ∧ W'.1 ≠ .fault := by
      have e : stepU tbl (.run c ρ k, m) = (match stepW tbl (.run c ρ k, m) with | some (.fault, _) => none | r => r) := by
        cases c with
        | store off idx v c' => exact absurd rfl (hc' off idx v c')
        | load off idx c' => exact absurd rfl (hd' off idx c')
        | _ => rfl
      rw [e] at hs
      split at hs
      · cases hs
      · next hn => exact ⟨hs, fun hf => hn W'.2 (by rw [hs, ← hf])⟩
    obtain ⟨n, -, h | ⟨-, -, h⟩⟩ := sim_step E hT h3 (codeB_ok hR hc' hd' h2) hw.1 fun _ => hw.2
    · exact ⟨n, h⟩
    · rcases h with h | h
      · exact absurd h r1
      · exact absurd h r2

/-- The steps under the test, up to the end; nothing, where the test says no, a step is missing or f is too small. -/
def runU (tbl : Table) (R : Room) : Nat → WSt × WMem → Option (List W × WMem)
  | 0, _ => none
  | f + 1, W => match W with
    | (.done ws, m) => some (ws, m)
    | (.run c ρ k, m) => if (roomB R c ρ k && codeB R ρ c) = true then (match stepU tbl (.run c ρ k, m) with | some W' => runU tbl R f W' | none => none) else none
    | _ => none

/-- **`runU_sim`: where the run comes to an end, the code without checks comes to the same end.** -/
theorem runU_sim {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {tbl : Table} (hT : TblOk C p tbl) (hck : C.chk = false) {R : Room} (hR : RoomOk R L) :
    ∀ (f : Nat) (X : WSt × WMem) (ws : List W) (m' : WMem) (s : Cpu), runU tbl R f X = some (ws, m') → R3 C p L X s → ∃ n, R3 C p L (.done ws, m') (runP p n s)
  | 0, _, _, _, _, h, _ => by cases h
  | f + 1, (.done ws', m), ws, m', s, h, h3 => by
    simp only [runU, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, h3⟩
  | f + 1, (.fault, m), _, _, _, h, _ => by cases h
  | f + 1, (.ovf, m), _, _, _, h, _ => by cases h
  | f + 1, (.run c ρ k, m), ws, m', s, h, h3 => by
    simp only [runU] at h
    split at h
    · next hb =>
      rw [Bool.and_eq_true] at hb
      split at h
      · next W' hs =>
        obtain ⟨n₁, h1⟩ := stepU_sim E hT hck hR h3 hb.1 hb.2 hs
        obtain ⟨n₂, h2⟩ := runU_sim E hT hck hR f W' ws m' _ h h1
        exact ⟨n₁ + n₂, by rw [runP_add]; exact h2⟩
      · cases h
    · cases h

/-- **From the driver's call to the end,** for the program that the compiler makes without checks. -/
theorem lower3u_runs {ilen : Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {p : Program} {L : Lay3} (hCdef : C = ctxOfB false ilen tbl main base) (hp : p = lower3B false ilen tbl main base)
    (hC : ∀ o, 1 ≤ ilen o) (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hT64 : tbl.length < 2 ^ 64) (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C))) {ρ₀ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hrip : s.rip = base) {R : Room} (hR : RoomOk R L)
    {f : Nat} {ws : List W} {m' : WMem} (h : runU tbl R f (.run main ρ₀ [], wm) = some (ws, m')) : ∃ n, R3 C p L (.done ws, m') (runP p n s) := by
  obtain ⟨hst, hF, hO, hRe, hM, hTb⟩ := lower3_placed hCdef hp hC hb
  have E : StepEnv C p L := ⟨hL, hcanon, hretc, hF, hO, hRe⟩
  have hT : TblOk C p tbl := ⟨by subst hCdef; rfl, by subst hCdef; exact hT64, hTb⟩
  have hE : Entry C p L main ρ₀ wm s := ⟨hD.stopped, by rw [hrip]; exact hst, by rw [hrip]; exact hstub, hM, hD.r14, hD.rbx,
    hD.r12, hD.rsp, hD.ret, hD.cb16, hD.cb24, hD.rep, hD.words, hD.hi, hD.stk⟩
  obtain ⟨n, h1⟩ := runU_sim E hT (by subst hCdef; rfl) hR f _ ws m' _ h (entry_r3 E hE)
  exact ⟨3 + n, by rw [runP_add]; exact h1⟩

end Brownfield.UR

#print axioms Brownfield.UR.stepU_sim
#print axioms Brownfield.UR.runU_sim
#print axioms Brownfield.UR.lower3u_runs
