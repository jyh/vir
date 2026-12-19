/-
  O95, STATUS-vir 982 (s4/PREDICTIONS-S4-DEFLATE-TIME.md, step 2): the machine steps of a whole word run. Generic, names no program.
    WC, Cheap       a word run with its cost, the sum of `scost` over its steps; every run from a state costs at most B
    cheap_static    code that makes no call into the table, for any table: `tcost`, the larger arm at each test
    runB, cheap_run a closed call, run on a budget (the pattern of `runC` and `safe_run` in RoomRun.lean)
    s3_run_t        the machine matches a word run of cost t in at most t steps, or leaves with RES
    s3_refines_t    the same from the entry stub, with the premises of `S3.s3_refines_from_s2S`
  Nothing proved is edited.
-/
import K7.TimeSim
import K7.RoomRun
import S3.Contain

namespace K7
open VIRC S3 X86

/-! ## The cost of a word run -/

/-- A word run from W to W₁ whose steps cost t together. -/
inductive WC (tbl : Table) : Nat → WSt × WMem → WSt × WMem → Prop
  | refl (W : WSt × WMem) : WC tbl 0 W W
  | step {t : Nat} {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem} {W' W₁ : WSt × WMem} :
      timed c = true → stepW tbl (.run c ρ k, m) = some W' → WC tbl t W' W₁ → WC tbl (scost tbl.length c + t) (.run c ρ k, m) W₁

/-- Every word run from W costs at most B. -/
def Cheap (tbl : Table) (B : Nat) (W : WSt × WMem) : Prop := ∀ n W₁, WN tbl n W W₁ → ∃ t, t ≤ B ∧ WC tbl t W W₁

variable {tbl : Table} {B : Nat}

theorem cheap_mono {B' : Nat} {W : WSt × WMem} (h : Cheap tbl B W) (hB : B ≤ B') : Cheap tbl B' W := fun n W₁ hr => by
  obtain ⟨t, h1, h2⟩ := h n W₁ hr; exact ⟨t, le_trans h1 hB, h2⟩

theorem cheap_step {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem} (hc : timed c = true)
    (hn : ∀ W', stepW tbl (.run c ρ k, m) = some W' → Cheap tbl B W') : Cheap tbl (scost tbl.length c + B) (.run c ρ k, m) := by
  intro n W₁ hr
  cases hr with
  | refl => exact ⟨0, Nat.zero_le _, .refl _⟩
  | step hs hr =>
    obtain ⟨t, h1, h2⟩ := hn _ hs _ _ hr
    exact ⟨_, Nat.add_le_add_left h1 _, .step hc hs h2⟩

theorem cheap_end {W : WSt × WMem} (h : stepW tbl W = none) : Cheap tbl B W := by
  intro n W₁ hr
  cases hr with
  | refl => exact ⟨0, Nat.zero_le _, .refl _⟩
  | step hs _ => rw [h] at hs; cases hs

theorem cheap_fault {m : WMem} : Cheap tbl B (.fault, m) := cheap_end rfl
theorem cheap_ovf {m : WMem} : Cheap tbl B (.ovf, m) := cheap_end rfl
theorem cheap_done {ws : List W} {m : WMem} : Cheap tbl B (.done ws, m) := cheap_end rfl

/-! ## Code that makes no call into the table -/

/-- The cost of a run of such a code up to its return, at most. -/
def tcost (nt : Nat) : WCode → Nat
  | .ret o => scost nt (.ret o)
  | .letE a b => 7 + (tcost nt a + tcost nt b)
  | .load off i c => scost nt (.load off i c) + tcost nt c
  | .store off i v c => scost nt (.store off i v c) + tcost nt c
  | .ite o a b => ecost o + 5 + max (tcost nt a) (tcost nt b)
  | .case o _ _ a b => ecost o + 11 + 2 * wid o + max (tcost nt a) (tcost nt b)
  | _ => 0

/-- The pending frames' share. -/
def kcost (nt : Nat) : List (WCode × List W) → Nat
  | [] => 0
  | (c, _) :: k => tcost nt c + kcost nt k

theorem timed_of_noCall {c : WCode} (h : noCall c = true) : timed c = true := by
  cases c <;> first | rfl | simp [noCall] at h

theorem scost_le_tcost (nt : Nat) {c : WCode} (h : noCall c = true) : scost nt c ≤ tcost nt c := by
  cases c <;> first | (simp only [scost, tcost]; omega) | simp [noCall] at h

/-- **tcost_step.** A step pays for itself. -/
theorem tcost_step {nt : Nat} {c c' : WCode} {ρ ρ' : List W} {k k' : List (WCode × List W)} {m m' : WMem} (hc : noCall c = true)
    (h : stepW tbl (.run c ρ k, m) = some (.run c' ρ' k', m')) :
    scost nt c + (tcost nt c' + kcost nt k') ≤ tcost nt c + kcost nt k := by
  cases c with
  | ret o =>
    simp only [stepW] at h
    split at h
    · simp at h
    · injrun h; simp only [tcost, kcost]; omega
    · simp at h
    · simp at h
  | letE a b =>
    simp only [stepW] at h
    injrun h; simp only [scost, tcost, kcost]; omega
  | load off idx kc =>
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; simp only [tcost]; omega
      · simp at h
    · simp at h
    · simp at h
  | store off idx v kc =>
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; simp only [tcost]; omega
      · simp at h
    · simp at h
    · simp at h
    · simp at h
  | ite o a b =>
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; simp only [scost, tcost]; omega
      · split at h
        · injrun h; simp only [scost, tcost]; omega
        · simp at h
    · simp at h
    · simp at h
  | case o n₁ n₂ a b =>
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; simp only [scost, tcost]; omega
      · split at h
        · injrun h; simp only [scost, tcost]; omega
        · simp at h
    · simp at h
    · simp at h
  | _ => simp [noCall] at hc

/-- **cheap_static.** Where the code and the pending frames make no call into the table, `tcost` bounds every run, whatever the table is. -/
theorem cheap_static {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem} (hc : noCall c = true)
    (hk : ∀ f ∈ k, noCall f.1 = true) : Cheap tbl (tcost tbl.length c + kcost tbl.length k) (.run c ρ k, m) := by
  intro n
  induction n generalizing c ρ k m with
  | zero => intro W₁ hr; cases hr; exact ⟨0, Nat.zero_le _, .refl _⟩
  | succ n ih =>
    intro W₁ hr
    cases hr with
    | step hs hr =>
      rename_i Wb
      obtain ⟨st, mb⟩ := Wb
      have hle := scost_le_tcost tbl.length hc
      cases st with
      | run cb ρb kb =>
        obtain ⟨g1, g2⟩ := noCall_step hc hk hs
        have hp := tcost_step (nt := tbl.length) hc hs
        obtain ⟨t, h1, h2⟩ := ih g1 g2 W₁ hr
        exact ⟨_, by omega, .step (timed_of_noCall hc) hs h2⟩
      | done ws =>
        obtain ⟨t, h1, h2⟩ := cheap_done (tbl := tbl) (B := 0) _ _ hr
        exact ⟨_, by omega, .step (timed_of_noCall hc) hs h2⟩
      | fault =>
        obtain ⟨t, h1, h2⟩ := cheap_fault (tbl := tbl) (B := 0) _ _ hr
        exact ⟨_, by omega, .step (timed_of_noCall hc) hs h2⟩
      | ovf =>
        obtain ⟨t, h1, h2⟩ := cheap_ovf (tbl := tbl) (B := 0) _ _ hr
        exact ⟨_, by omega, .step (timed_of_noCall hc) hs h2⟩

/-! ## One step at a time -/

section
variable {ρ : List W} {k : List (WCode × List W)} {m : WMem}

theorem cheap_load {off : Nat} {idx : WOpd} {c : WCode} {a len i : W} (h1 : ρ[off]? = some a) (h2 : ρ[off + 1]? = some len)
    (h3 : evalW ρ idx = .ok [i]) (hn : Cheap tbl B (.run c (m (cellAddr a i) :: ρ) k, m)) :
    Cheap tbl (scost tbl.length (.load off idx c) + B) (.run (.load off idx c) ρ k, m) := by
  refine cheap_step rfl (fun W' hs => ?_)
  simp only [stepW, h1, h2, h3] at hs
  split_ifs at hs <;> (cases hs; first | exact hn | exact cheap_fault)

theorem cheap_ite {o : WOpd} {c₁ c₂ : WCode} {b : Bool} (h : evalW ρ o = .ok [boolW b])
    (h1 : b = true → Cheap tbl B (.run c₁ ρ k, m)) (h2 : b = false → Cheap tbl B (.run c₂ ρ k, m)) :
    Cheap tbl (scost tbl.length (.ite o c₁ c₂) + B) (.run (.ite o c₁ c₂) ρ k, m) := by
  refine cheap_step rfl (fun W' hs => ?_)
  simp only [stepW, h] at hs
  cases b with
  | true => simp only [boolW, if_true] at hs; cases hs; exact h1 rfl
  | false =>
    rw [show boolW false = 0 from rfl, if_neg (by decide), if_pos rfl] at hs
    cases hs; exact h2 rfl

theorem cheap_letE {c₁ c₂ : WCode} (hn : Cheap tbl B (.run c₁ ρ ((c₂, ρ) :: k), m)) :
    Cheap tbl (scost tbl.length (.letE c₁ c₂) + B) (.run (.letE c₁ c₂) ρ k, m) := by
  refine cheap_step rfl (fun W' hs => ?_)
  simp only [stepW] at hs
  cases hs; exact hn

theorem cheap_app {f x : WOpd} {l : W} {ws : List W} {b : WCode} (h1 : evalW ρ f = .ok [l]) (h2 : evalW ρ x = .ok ws)
    (h3 : tbl[l.toNat]? = some (true, b)) (hn : Cheap tbl B (.run b (ws ++ [l]) k, m)) :
    Cheap tbl (scost tbl.length (.app f x) + B) (.run (.app f x) ρ k, m) := by
  refine cheap_step rfl (fun W' hs => ?_)
  simp only [stepW, h1, h2, h3] at hs
  cases hs; exact hn

end

/-! ## A closed call, run on a budget -/

/-- Run a code that makes no memory operation, with fuel and a budget of machine steps. The answer is the returned words, if the budget
    pays for every step. A memory operation, an overflow, a bad shape or the end of the fuel gives no answer. -/
def runB (tbl : Table) : Nat → Nat → WCode → List W → List (WCode × List W) → Option (List W)
  | 0, _, _, _, _ => none
  | n + 1, B, c, ρ, k =>
    if scost tbl.length c ≤ B then
      match c with
      | .ret o => match evalW ρ o, k with
        | .ok ws, [] => some ws
        | .ok ws, (c', ρ') :: k' => runB tbl n (B - scost tbl.length (.ret o)) c' (ws ++ ρ') k'
        | _, _ => none
      | .letE a b => runB tbl n (B - scost tbl.length (.letE a b)) a ρ ((b, ρ) :: k)
      | .app f x => match evalW ρ f, evalW ρ x with
        | .ok [l], .ok ws => match tbl[l.toNat]? with
          | some (false, b) => runB tbl n (B - scost tbl.length (.app f x)) b ws k
          | some (true, b) => runB tbl n (B - scost tbl.length (.app f x)) b (ws ++ [l]) k
          | none => none
        | _, _ => none
      | .ite o a b => match evalW ρ o with
        | .ok [x] => if x = 1 then runB tbl n (B - scost tbl.length (.ite o a b)) a ρ k
            else if x = 0 then runB tbl n (B - scost tbl.length (.ite o a b)) b ρ k else none
        | _ => none
      | _ => none
    else none

/-- **cheap_run.** If `runB` answers within B, the same run above the frame (c₂, ρ₂) and any frames K costs at most B more than what
    follows its return. -/
theorem cheap_run {B' : Nat} {c₂ : WCode} {ρ₂ : List W} {K : List (WCode × List W)} :
    ∀ (n B : Nat) (c : WCode) (ρ : List W) (k : List (WCode × List W)) (ws : List W),
      runB tbl n B c ρ k = some ws → ∀ (m : WMem), Cheap tbl B' (.run c₂ (ws ++ ρ₂) K, m) →
        Cheap tbl (B + B') (.run c ρ (k ++ (c₂, ρ₂) :: K), m) := by
  intro n
  induction n with
  | zero => intro B c ρ k ws h; simp [runB] at h
  | succ n ih =>
    intro B c ρ k ws h m hn
    unfold runB at h
    split at h
    · rename_i hb
      have go : timed c = true → (∀ W', stepW tbl (.run c ρ (k ++ (c₂, ρ₂) :: K), m) = some W' →
          Cheap tbl (B - scost tbl.length c + B') W') → Cheap tbl (B + B') (.run c ρ (k ++ (c₂, ρ₂) :: K), m) :=
        fun hc h' => cheap_mono (cheap_step hc h') (by omega)
      cases c with
      | ret o =>
        refine go rfl (fun W' hs => ?_)
        simp only at h
        split at h
        · rename_i ws' he
          simp only [Option.some.injEq] at h
          subst h
          simp only [stepW, he, List.nil_append] at hs
          cases hs; exact cheap_mono hn (by omega)
        · rename_i ws' c' ρ' k' he
          simp only [stepW, he, List.cons_append] at hs
          cases hs; exact ih _ _ _ _ _ h _ hn
        · simp at h
      | letE a b =>
        refine go rfl (fun W' hs => ?_)
        simp only at h
        simp only [stepW] at hs
        cases hs
        exact ih _ a ρ ((b, ρ) :: k) ws h _ hn
      | app f x =>
        refine go rfl (fun W' hs => ?_)
        simp only at h
        split at h
        · rename_i l ws' h1 h2
          split at h
          · rename_i b h3
            simp only [stepW, h1, h2, h3] at hs
            cases hs; exact ih _ _ _ _ _ h _ hn
          · rename_i b h3
            simp only [stepW, h1, h2, h3] at hs
            cases hs; exact ih _ _ _ _ _ h _ hn
          · simp at h
        · simp at h
      | ite o a b =>
        refine go rfl (fun W' hs => ?_)
        simp only at h
        split at h
        · rename_i x h1
          simp only [stepW, h1] at hs
          split_ifs at h hs with hx hy
          · cases hs; exact ih _ _ _ _ _ h _ hn
          · cases hs; exact ih _ _ _ _ _ h _ hn
        · simp at h
      | _ => simp at h
    · simp at h

/-! ## The machine's run -/

/-- **s3_run_t.** A word run of cost t, from an R3 state, with `StepOk` at every state it reaches: the machine reaches R3 at the run's end in
    at most t steps, or some reached word state has a reason for RES. -/
theorem s3_run_t {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) (hT : TblOk C p tbl) {t : Nat} {W Wf : WSt × WMem}
    (hrun : WC tbl t W Wf) : ∀ s, R3 C p L W s → (∀ k W₁, WN tbl k W W₁ → StepOk L W₁.1) →
      (C.chk = false → ∀ k W₁, WN tbl k W W₁ → W₁.1 ≠ .fault) →
      (∃ m, m ≤ t ∧ R3 C p L Wf (runP p m s)) ∨ ∃ k Wr, WN tbl k W Wr ∧ ResWhy L Wr.1 := by
  induction hrun with
  | refl W => intro s hR _ _; exact Or.inl ⟨0, le_refl _, hR⟩
  | step hc hst _ ih =>
    intro s hR hok hnf
    obtain ⟨n₁, -, ⟨hb, h⟩ | ⟨-, -, h3⟩⟩ :=
      sim_step_t E hT hc hR (hok 0 _ (.refl _)) hst (fun hc => hnf hc 1 _ (.step hst (.refl _)))
    · rcases ih _ h (fun k W₁ hk => hok (k + 1) W₁ (.step hst hk)) (fun hc k W₁ hk => hnf hc (k + 1) W₁ (.step hst hk)) with
        ⟨m, hm, hR'⟩ | ⟨k, Wr, hk, hy⟩
      · exact Or.inl ⟨n₁ + m, by omega, by rw [runP_add]; exact hR'⟩
      · exact Or.inr ⟨k + 1, Wr, .step hst hk, hy⟩
    · exact Or.inr ⟨0, _, .refl _, h3⟩

/-- **s3_refines_t.** `S3.s3_refines_from_s2S` for a word run of cost t: at most t + 3 machine steps from the entry stub. -/
theorem s3_refines_t {b : Bool} {ilen : X86.Op → Nat} {main : WCode} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    {lay : Int → W} {τfin : VIRL2.Ty₂} {I₀ : St × VIRL2.Store}
    (hCdef : C = ctxOfB b ilen tbl main base) (hsub : ∀ a i, (lower3B b ilen tbl main base).at? a = some i → p.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hT64 : tbl.length < 2 ^ 64)
    (hNm : needW main ≤ L.bufN) (hNt : ∀ e ∈ tbl, needW e.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {ρ₀ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hrip : s.rip = base)
    (h0 : SRel tbl lay τfin I₀ (.run main ρ₀ [], wm)) (hlive : ∀ a, VIRBridge.Live I₀.2 lay a → L.live a)
    (hnf : C.chk = false → ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → W₁.1 ≠ .fault)
    {t : Nat} {Wf : WSt × WMem} (hrun : WC tbl t (.run main ρ₀ [], wm) Wf) :
    (∃ m, m ≤ t + 3 ∧ R3 C p L Wf (runP p m s)) ∨ ∃ k Wr, WN tbl k (.run main ρ₀ [], wm) Wr ∧ ResWhy L Wr.1 := by
  obtain ⟨hst, hF, hO, hR, hM, hTb⟩ := lower3_placedS hCdef hsub hC hb
  have E : StepEnv C p L := ⟨hL, hcanon, hretc, hF, hO, hR⟩
  have hT : TblOk C p tbl := ⟨by subst hCdef; rfl, by subst hCdef; exact hT64, hTb⟩
  have hE : Entry C p L main ρ₀ wm s := ⟨hD.stopped, by rw [hrip]; exact hst, by rw [hrip]; exact hstub, hM, hD.r14, hD.rbx,
    hD.r12, hD.rsp, hD.ret, hD.cb16, hD.cb24, hD.rep, hD.words, hD.hi, hD.stk⟩
  have hsem : ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → StepSem L W₁.1 := by
    intro k W₁ hk
    rcases srel_reach_R hT64 hk h0 with ⟨I₁, h1, h2⟩ | ht
    · exact stepSem_of_srel hT64 h1 (fun a ha => hlive a (live_of_R h2 a ha))
    · obtain ⟨w, m⟩ := W₁
      rcases ht with ht | ht <;> (simp only at ht; subst ht; trivial)
  rcases s3_run_t E hT hrun (runP p 3 s) (entry_r3 E hE)
      (fun k W₁ hk => stepOk_of (needOk_run hNt hk ⟨hNm, by simp⟩) (hsem k W₁ hk)) hnf with ⟨m, hm, h⟩ | h
  · exact Or.inl ⟨3 + m, by omega, by rw [runP_add]; exact h⟩
  · exact Or.inr h

end K7

#print axioms K7.cheap_static
#print axioms K7.cheap_run
#print axioms K7.s3_refines_t
