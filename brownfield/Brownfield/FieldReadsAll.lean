/-
  STATUS-vir row 995 (PREDICTIONS-FIELD-READS-ALL): THE PASS OF FieldReads.lean UNDER THE COMPOSITION THAT EVERY x86 THEOREM OF THE LAYER APPLIES. GENERIC.
  - `wid_optO`, `need_optO`: the pass keeps an operand's width and never asks for more of BUF;
  - `roomy_opt`: so the Boolean on the room (RoomTail.lean) has the same value before and after the pass, with the same three numbers;
  - `compile_x86_noovf_opt`, `compile_x86_mem_opt`: G and G_mem for the program after the pass, given that room. Their conclusions have G's shape, with the second
    alternative that the room excludes, so that a proof that applies G applies them as it stands. The relation on values, VRel, still names the OLD table: it
    reads a table for function values only, and a C function returns none.
-/
import Brownfield.FieldReads
import Brownfield.RoomTail
import Brownfield.S2B.ComposeMemT

namespace Brownfield.FR
open VIRC VIRL1 VIRL2 X86 S3

/-! ## Widths and the needs of BUF -/

theorem wid_mkTake (n : Nat) (a : WOpd) : wid (mkTake n a) = min n (wid a) := by cases a <;> rfl
theorem wid_mkDrop (n : Nat) (a : WOpd) : wid (mkDrop n a) = wid a - n := by cases a <;> rfl

theorem wid_optO : ∀ o : WOpd, wid (optO o) = wid o
  | .slice _ _ | .imm _ | .arith _ _ _ | .bnot _ => rfl
  | .take n a => by rw [optO, wid_mkTake, wid_optO a]; rfl
  | .drop n a => by rw [optO, wid_mkDrop, wid_optO a]; rfl
  | .cat a b => by simp only [optO, wid, wid_optO a, wid_optO b]
  | .tag _ _ a => by simp only [optO, wid, wid_optO a]

theorem need_mkTake (n : Nat) (a : WOpd) : need (mkTake n a) ≤ need a := by
  cases a <;> simp only [mkTake, need] <;> omega
theorem need_mkDrop (n : Nat) (a : WOpd) : need (mkDrop n a) ≤ need a := by
  cases a <;> simp only [mkDrop, need] <;> omega

theorem need_optO : ∀ o : WOpd, need (optO o) ≤ need o
  | .slice _ _ | .imm _ => le_refl _
  | .take n a => by rw [optO]; exact le_trans (need_mkTake n _) (need_optO a)
  | .drop n a => by rw [optO]; exact le_trans (need_mkDrop n _) (need_optO a)
  | .arith _ a b => by have := need_optO a; have := need_optO b; simp only [optO, need]; omega
  | .bnot a => by have := need_optO a; simp only [optO, need]; omega
  | .cat a b => by have := need_optO a; have := need_optO b; simp only [optO, need, wid_optO a]; omega
  | .tag _ _ a => by have := need_optO a; simp only [optO, need, wid_optO a]; omega

theorem need_catOf : ∀ os : List WOpd, need (catOf (os.map optO)) ≤ need (catOf os)
  | [] => le_refl _
  | o :: os => by
    have := need_optO o; have := need_catOf os
    simp only [List.map_cons, catOf, need, wid_optO o]; omega

theorem needW_optC : ∀ c : WCode, needW (optC c) ≤ needW c
  | .ret o => need_optO o
  | .letE a b => by have := needW_optC a; have := needW_optC b; simp only [optC, needW]; omega
  | .load _ i k => by have := need_optO i; have := needW_optC k; simp only [optC, needW]; omega
  | .store _ i v k => by have := need_optO i; have := need_optO v; have := needW_optC k; simp only [optC, needW]; omega
  | .app f x => by have := need_optO f; have := need_optO x; simp only [optC, needW]; omega
  | .ite o a b => by have := need_optO o; have := needW_optC a; have := needW_optC b; simp only [optC, needW]; omega
  | .case o _ _ a b => by have := need_optO o; have := needW_optC a; have := needW_optC b; simp only [optC, needW]; omega
  | .mop q os k => by
    have := need_catOf os; have := needW_optC k
    simp only [optC, needW, needMop, List.length_map]; split <;> omega

/-! ## The room -/

theorem rW_optC : ∀ c : WCode, rW (optC c) = rW c
  | .ret o => wid_optO o
  | .letE _ b => rW_optC b
  | .load _ _ k | .store _ _ _ k | .mop _ _ k => rW_optC k
  | .app _ _ => rfl
  | .ite _ a b | .case _ _ _ a b => by simp only [optC, rW, rW_optC a, rW_optC b]

theorem envM_optC : ∀ (c : WCode) (n : Nat), envM (optC c) n = envM c n
  | .ret o, n => by simp only [optC, envM, wid_optO]
  | .letE a b, n => by simp only [optC, envM, envM_optC a, envM_optC b, rW_optC a]
  | .load _ _ k, n | .store _ _ _ k, n | .mop _ _ k, n => by simp only [optC, envM, envM_optC k]
  | .app _ x, n => by simp only [optC, envM, wid_optO]
  | .ite _ a b, n => by simp only [optC, envM, envM_optC a, envM_optC b]
  | .case o _ _ a b, n => by simp only [optC, envM, envM_optC a, envM_optC b, wid_optO]

theorem frD_optC : ∀ c : WCode, frD (optC c) = frD c
  | .ret _ | .app _ _ => rfl
  | .letE a b | .ite _ a b | .case _ _ _ a b => by simp only [optC, frD, frD_optC a, frD_optC b]
  | .load _ _ k | .store _ _ _ k | .mop _ _ k => by simp only [optC, frD, frD_optC k]

theorem noCall_optC : ∀ c : WCode, RT.noCall (optC c) = RT.noCall c
  | .ret _ | .app _ _ => rfl
  | .letE a b | .ite _ a b | .case _ _ _ a b => by simp only [optC, RT.noCall, noCall_optC a, noCall_optC b]
  | .load _ _ k | .store _ _ _ k | .mop _ _ k => by simp only [optC, RT.noCall, noCall_optC k]

theorem tailOnly_optC (A : Nat) : ∀ c : WCode, RT.tailOnly A (optC c) = RT.tailOnly A c
  | .ret _ => rfl
  | .app _ x => by simp only [optC, RT.tailOnly, wid_optO]
  | .letE a b => by simp only [optC, RT.tailOnly, noCall_optC a, tailOnly_optC A b]
  | .ite _ a b | .case _ _ _ a b => by simp only [optC, RT.tailOnly, tailOnly_optC A a, tailOnly_optC A b]
  | .load _ _ k | .store _ _ _ k | .mop _ _ k => by simp only [optC, RT.tailOnly, tailOnly_optC A k]

/-- **roomy_opt.** The pass changes neither the form of the calls nor the two numbers of the room. -/
theorem roomy_opt (A E F : Nat) (tbl : Table) (main : WCode) (n : Nat) :
    RT.roomy A E F (optT tbl) (optC main) n = RT.roomy A E F tbl main n := by
  simp only [RT.roomy, optT, List.all_map, Function.comp_def, tailOnly_optC, envM_optC, frD_optC]

/-! ## The composition -/

theorem wc_of_wn {tbl : Table} {n : Nat} {W W₁ : WSt × WMem} (h : WN tbl n W W₁) : ∃ t, NS.WC tbl t W W₁ := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step hs hr ih =>
    rename_i n s s' s''
    obtain ⟨t, ht⟩ := ih
    obtain ⟨w, m⟩ := s
    cases w with
    | run c ρ k => exact ⟨_, .step hs ht⟩
    | _ => simp [stepW] at hs

/-- **G_mem after the pass.** G_mem's premises with the new program in those about the machine, and room for the old program's numbers. -/
theorem compile_x86_mem_opt {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOfU ilen (optT (lower2T Γ₀ e []).2) (optC (lower2T Γ₀ e []).1) base)
    (hp : p = lower3u ilen (optT (lower2T Γ₀ e []).2) (optC (lower2T Γ₀ e []).1) base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (optT (lower2T Γ₀ e []).2) (optC (lower2T Γ₀ e []).1)) < 2 ^ 64)
    (hNm : needW (optC (lower2T Γ₀ e []).1) ≤ L.bufN) (hNt : ∀ x ∈ optT (lower2T Γ₀ e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L ρw₀ m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) (hP : S3.NoFaultP vs e σ)
    (hsrc : SrcInRange (instL 0 vs e, σ))
    {A E F n : Nat} (hroom : RT.roomy A E F (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 n = true) (hn : ρw₀.length = n)
    (hEnv : 8 * E ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (F + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧
        Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R) ∨
      (∃ j Wr, WN (optT (lower2T Γ₀ e []).2) j (.run (optC (lower2T Γ₀ e []).1) ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s)) := by
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  intro a σ' w hs hw'
  obtain ⟨k, ws, m', hrun, hv, hl', hm', hR'⟩ :=
    VIRC.B.compile_refines_mem_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc a σ' w hs hw'
  obtain ⟨t, hc⟩ := wc_of_wn (opt_run hrun (by simp))
  rcases s3_refines_opt (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hCdef hp hC hb hT hNm hNt hL hcanon hretc hstub hD hrip h0 hlive
      (fun k W₁ hk => S3.B.word_no_fault Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hP hk) hrun hc with ⟨mm, -, hR⟩ | ⟨j, Wr, hW, hr⟩
  · exact ⟨mm, .inl ⟨ws, m', hR, hv, hl', hm', hR'⟩⟩
  · exact absurd hr (RT.roomy_noRes ((roomy_opt A E F _ _ n).trans hroom) hn hEnv hStk j Wr hW)

/-- **G after the pass**: the same with the returned value alone. -/
theorem compile_x86_noovf_opt {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOfU ilen (optT (lower2T Γ₀ e []).2) (optC (lower2T Γ₀ e []).1) base)
    (hp : p = lower3u ilen (optT (lower2T Γ₀ e []).2) (optC (lower2T Γ₀ e []).1) base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (optT (lower2T Γ₀ e []).2) (optC (lower2T Γ₀ e []).1)) < 2 ^ 64)
    (hNm : needW (optC (lower2T Γ₀ e []).1) ≤ L.bufN) (hNt : ∀ x ∈ optT (lower2T Γ₀ e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L ρw₀ m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) (hP : S3.NoFaultP vs e σ)
    (hsrc : SrcInRange (instL 0 vs e, σ))
    {A E F n : Nat} (hroom : RT.roomy A E F (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 n = true) (hn : ρw₀.length = n)
    (hEnv : 8 * E ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (F + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws) ∨
      (∃ j Wr, WN (optT (lower2T Γ₀ e []).2) j (.run (optC (lower2T Γ₀ e []).1) ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s)) := by
  intro a σ' w hs hw'
  obtain ⟨mm, ⟨ws, m', hR, hv, -⟩ | h⟩ := compile_x86_mem_opt Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hCdef hp hC hb hNm hNt hL hcanon
    hretc hstub hD hrip hlive hP hsrc hroom hn hEnv hStk a σ' w hs hw'
  · exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩
  · exact ⟨mm, .inr h⟩

end Brownfield.FR

#print axioms Brownfield.FR.needW_optC
#print axioms Brownfield.FR.roomy_opt
#print axioms Brownfield.FR.compile_x86_mem_opt
#print axioms Brownfield.FR.compile_x86_noovf_opt
