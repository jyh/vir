/-
  STATUS-vir row 997 (PREDICTIONS-PARAMS): the machine side of Params.lean. GENERIC: names no program.
  - `s3_refines_sem`: `s3_refines_n` (StepsRun.lean) with the lowering's condition on the reached states as a premise, in place of the source relation that it came from;
  - `opt_conditions`: that condition, and "no fault", for the program after the pass of FieldReads.lean;
  - `compile_x86_mem_fn`, `compile_x86_noovf_fn`: G_mem and G for a program P that takes the words xs behind its first environment. `hPin` says that P with xs put in is the
    compiled program after the pass; P and its table T are the same for every xs.
-/
import Brownfield.Params

namespace Brownfield.PA
open VIRC VIRL1 VIRL2 X86 S3 Brownfield.FR

/-- **s3_refines_sem.** -/
theorem s3_refines_sem {ilen : X86.Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOfU ilen tbl main base) (hp : p = lower3u ilen tbl main base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hT64 : tbl.length < 2 ^ 64)
    (hNm : needW main ≤ L.bufN) (hNt : ∀ e ∈ tbl, needW e.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {ρ₀ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hrip : s.rip = base)
    (hsem : ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → StepSem L W₁.1) (hnf : ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → W₁.1 ≠ .fault)
    {t : Nat} {Wf : WSt × WMem} (hrun : NS.WC tbl t (.run main ρ₀ [], wm) Wf) :
    (∃ m, m ≤ t + 3 ∧ R3 C p L Wf (runP p m s)) ∨ ∃ k Wr, WN tbl k (.run main ρ₀ [], wm) Wr ∧ ResWhy L Wr.1 := by
  obtain ⟨hst, hF, hO, hR, hM, hTb⟩ := lower3_placed (bc := false) hCdef hp hC hb
  have E : StepEnv C p L := ⟨hL, hcanon, hretc, hF, hO, hR⟩
  have hC' : ∀ o, 1 ≤ C.ilen o := by subst hCdef; exact hC
  have hT : TblOk C p tbl := ⟨by subst hCdef; rfl, by subst hCdef; exact hT64, hTb⟩
  have hE : Entry C p L main ρ₀ wm s := ⟨hD.stopped, by rw [hrip]; exact hst, by rw [hrip]; exact hstub, hM, hD.r14, hD.rbx,
    hD.r12, hD.rsp, hD.ret, hD.cb16, hD.cb24, hD.rep, hD.words, hD.hi, hD.stk⟩
  obtain ⟨f1, f2⟩ := NS.fits_all (N := bytes C (allCode C tbl main)) (le_refl _)
  rcases NS.s3_run_n E hC' hT hb hrun (runP p 3 s) (entry_r3 E hE)
      (fun k W₁ hk => stepOk_of (needOk_run hNt hk ⟨hNm, by simp⟩) (hsem k W₁ hk))
      (fun k W₁ hk => NS.fits_run f2 hk ⟨f1, by simp⟩) (fun _ => hnf) with ⟨m, hm, h⟩ | h
  · exact Or.inl ⟨3 + m, by omega, by rw [runP_add]; exact h⟩
  · exact Or.inr h

/-- **opt_conditions.** What the lowering needs at every reached state of the program after the pass, from the old program's finished run. -/
theorem opt_conditions {tbl : Table} {main : WCode} {L : Lay3} {lay : Int → W} {τfin : VIRL2.Ty₂} {I₀ : St × VIRL2.Store} (hT64 : tbl.length < 2 ^ 64)
    {ρ₀ : List W} {wm : WMem} (h0 : VIRC.B.SRel tbl lay τfin I₀ (.run main ρ₀ [], wm)) (hlive : ∀ a, VIRBridge.Live I₀.2 lay a → L.live a)
    (hnf : ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → W₁.1 ≠ .fault)
    {n : Nat} {ws : List W} {m' : WMem} (hold : WN tbl n (.run main ρ₀ [], wm) (.done ws, m')) :
    ∀ k W₁, WN (optT tbl) k (.run (optC main) ρ₀ [], wm) W₁ → StepSem L W₁.1 ∧ W₁.1 ≠ .fault := by
  intro k W₁ hk
  obtain ⟨W₂, g1, rfl, g3⟩ := opt_reach hold ⟨ws, rfl⟩ hk
  refine ⟨opt_sem ?_ g3, ?_⟩
  · rcases S3.B.srel_reach_R hT64 g1 h0 with ⟨I₁, h1, h2⟩ | ht
    · exact S3.B.stepSem_of_srel hT64 h1 (fun a ha => hlive a (live_of_R h2 a ha))
    · obtain ⟨w, m⟩ := W₂
      rcases ht with ht | ht <;> (simp only at ht; subst ht; trivial)
  · have := hnf k _ g1
    obtain ⟨w, m⟩ := W₂
    cases w <;> simp_all [img]

/-- **G_mem for P.** -/
theorem compile_x86_mem_fn {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {xs : List W} {T : Table} {P : WCode} (hT' : T = optT (lower2T Γ₀ e []).2) (hPin : inC xs ρw₀.length P = optC (lower2T Γ₀ e []).1)
    (hPok : okC xs.length ρw₀.length P = true)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOfU ilen T P base)
    (hp : p = lower3u ilen T P base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C T P) < 2 ^ 64)
    (hNm : needW P ≤ L.bufN) (hNt : ∀ x ∈ T, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L (ρw₀ ++ xs) m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) (hP : S3.NoFaultP vs e σ)
    (hsrc : SrcInRange (instL 0 vs e, σ))
    {A E F n : Nat} (hroom : RT.roomy A E F T P n = true) (hn : (ρw₀ ++ xs).length = n)
    (hEnv : 8 * E ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (F + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧
        Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R) ∨
      (∃ j Wr, WN T j (.run P (ρw₀ ++ xs) [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s)) := by
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  intro a σ' w hs hw'
  obtain ⟨k, ws, m', hrun, hv, hl', hm', hR'⟩ :=
    VIRC.B.compile_refines_mem_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc a σ' w hs hw'
  have cond := opt_conditions (L := L) (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hT h0 hlive
    (fun k W₁ hk => S3.B.word_no_fault Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hP hk) hrun
  have hopt := opt_run hrun (by simp)
  simp only [img, List.map_nil] at hopt
  rw [← hT', ← hPin] at cond hopt
  have hrel : Rel xs (.run (inC xs ρw₀.length P) ρw₀ []) (.run P (ρw₀ ++ xs) []) := .run rfl hPok (.inl rfl) (.nil 0)
  obtain ⟨t₁, hnew, hend⟩ := rel_run hopt hrel
  cases hend
  obtain ⟨t, hc⟩ := wc_of_wn hnew
  have cond' : ∀ k W₁, WN T k (.run P (ρw₀ ++ xs) [], m) W₁ → StepSem L W₁.1 ∧ W₁.1 ≠ .fault := by
    intro k W₁ hk
    obtain ⟨s₁, g1, g2⟩ := rel_run' hk hrel
    obtain ⟨c1, c2⟩ := cond k _ g1
    refine ⟨rel_sem g2 c1, fun h => ?_⟩
    rw [h] at g2
    cases g2
    exact c2 rfl
  have hT2 : T.length < 2 ^ 64 := by rw [hT']; simpa [optT] using hT
  rcases s3_refines_sem hCdef hp hC hb hT2 hNm hNt hL hcanon hretc hstub hD hrip (fun k W₁ hk => (cond' k W₁ hk).1) (fun k W₁ hk => (cond' k W₁ hk).2) hc with
    ⟨mm, -, hR⟩ | ⟨j, Wr, hW, hr⟩
  · exact ⟨mm, .inl ⟨ws, m', hR, hv, hl', hm', hR'⟩⟩
  · exact absurd hr (RT.roomy_noRes hroom hn hEnv hStk j Wr hW)

/-- **G for P**: the same with the returned value alone. -/
theorem compile_x86_noovf_fn {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {xs : List W} {T : Table} {P : WCode} (hT' : T = optT (lower2T Γ₀ e []).2) (hPin : inC xs ρw₀.length P = optC (lower2T Γ₀ e []).1)
    (hPok : okC xs.length ρw₀.length P = true)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOfU ilen T P base)
    (hp : p = lower3u ilen T P base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C T P) < 2 ^ 64)
    (hNm : needW P ≤ L.bufN) (hNt : ∀ x ∈ T, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L (ρw₀ ++ xs) m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) (hP : S3.NoFaultP vs e σ)
    (hsrc : SrcInRange (instL 0 vs e, σ))
    {A E F n : Nat} (hroom : RT.roomy A E F T P n = true) (hn : (ρw₀ ++ xs).length = n)
    (hEnv : 8 * E ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (F + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws) ∨
      (∃ j Wr, WN T j (.run P (ρw₀ ++ xs) [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s)) := by
  intro a σ' w hs hw'
  obtain ⟨mm, ⟨ws, m', hR, hv, -⟩ | h⟩ := compile_x86_mem_fn Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hT' hPin hPok hCdef hp hC hb hNm hNt hL hcanon
    hretc hstub hD hrip hlive hP hsrc hroom hn hEnv hStk a σ' w hs hw'
  · exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩
  · exact ⟨mm, .inr h⟩

end Brownfield.PA

#print axioms Brownfield.PA.s3_refines_sem
#print axioms Brownfield.PA.compile_x86_mem_fn
#print axioms Brownfield.PA.compile_x86_noovf_fn
