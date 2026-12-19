/-
  STATUS-vir row 999 (PREDICTIONS-PARAMS-STEPS): A NUMBER OF STEPS FOR A PROGRAM THAT TAKES ITS ARGUMENTS FROM THE CALLER. GENERIC: names no program.
  - `cost_inC`: a step of P costs what it costs with the words put in: a read of n words and an immediate of n words take 2 n instructions each;
  - `rel_wc`: so a priced run of the one is a priced run of the other, at the same price;
  - `compile_x86_steps_fn`: `compile_x86_mem_fn` with a number, from a bound on the word runs of the program that has the words in its code.
-/
import Brownfield.ParamsX86

namespace Brownfield.PA
open VIRC VIRL1 VIRL2 X86 S3 K7 Brownfield.FR

theorem wid_inO {xs : List W} {d : Nat} : ∀ o : WOpd, okO xs.length d o = true → wid (inO xs d o) = wid o
  | .slice off len, h => by
    simp only [okO, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h1 : off + len ≤ d
    · simp only [inO, if_pos h1]
    · obtain ⟨h2, h3⟩ := h.resolve_left h1
      simp only [inO, if_neg h1, wid, List.length_take, List.length_drop]; omega
  | .imm _, _ | .arith _ _ _, _ | .bnot _, _ => rfl
  | .cat a b, h => by simp only [okO, Bool.and_eq_true] at h; simp only [inO, wid, wid_inO a h.1, wid_inO b h.2]
  | .take _ a, h => by simp only [inO, wid, wid_inO a h]
  | .drop _ a, h => by simp only [inO, wid, wid_inO a h]
  | .tag _ _ a, h => by simp only [inO, wid, wid_inO a h]

theorem ecost_inO {xs : List W} {d : Nat} : ∀ o : WOpd, okO xs.length d o = true → ecost (inO xs d o) = ecost o
  | .slice off len, h => by
    have hw := wid_inO (xs := xs) (d := d) (.slice off len) h
    by_cases h1 : off + len ≤ d
    · simp only [inO, if_pos h1]
    · simp only [inO, if_neg h1, wid] at hw ⊢
      simp only [ecost, hw]
  | .imm _, _ => rfl
  | .arith _ a b, h => by simp only [okO, Bool.and_eq_true] at h; simp only [inO, ecost, ecost_inO a h.1, ecost_inO b h.2]
  | .bnot a, h => by simp only [inO, ecost, ecost_inO a h]
  | .cat a b, h => by simp only [okO, Bool.and_eq_true] at h; simp only [inO, ecost, ecost_inO a h.1, ecost_inO b h.2]
  | .take _ a, h => by simp only [inO, ecost, ecost_inO a h]
  | .drop _ a, h => by simp only [inO, ecost, ecost_inO a h, wid_inO a h]
  | .tag _ _ a, h => by simp only [inO, ecost, ecost_inO a h]

theorem ecost_inL {xs : List W} {d : Nat} : ∀ os : List WOpd, os.all (okO xs.length d) = true → ecost (catOf (os.map (inO xs d))) = ecost (catOf os)
  | [], _ => rfl
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, catOf, ecost, ecost_inO o h.1, ecost_inL os h.2]

/-- **cost_inC.** -/
theorem cost_inC {xs : List W} (nt : Nat) {d : Nat} {c : WCode} (h : okC xs.length d c = true) : NS.cost nt (inC xs d c) = NS.cost nt c := by
  cases c <;> simp only [okC, Bool.and_eq_true] at h <;> simp only [inC, NS.cost, scost, appCost]
  case ret o => rw [ecost_inO o h, wid_inO o h]
  case load off i k => rw [ecost_inO i h.1.2]
  case store off i v k => rw [ecost_inO i h.1.1.2, ecost_inO v h.1.2]
  case app f x => rw [ecost_inO f h.1, ecost_inO x h.2, wid_inO x h.2]
  case ite o a b => rw [ecost_inO o h.1.1]
  case case o n₁ n₂ a b => rw [ecost_inO o h.1.1.1.1, wid_inO o h.1.1.1.1]
  case mop q os k => rw [ecost_inL os h.1]

/-- **rel_wc.** A priced run from the first of two related states is one from the second, at the same price. -/
theorem rel_wc {tbl : Table} {xs : List W} {n : Nat} {W W₁ : WSt × WMem} (h : NS.WC tbl n W W₁) : ∀ {t : WSt}, Rel xs W.1 t →
    ∃ t₁, NS.WC tbl n (t, W.2) (t₁, W₁.2) ∧ Rel xs W₁.1 t₁ := by
  induction h with
  | refl W => exact fun hr => ⟨_, .refl _, hr⟩
  | @step n c ρ k m W' W₁ hs _ ih =>
    intro t hr
    obtain ⟨c', ρ', k', rfl, hc⟩ : ∃ c' ρ' k', t = .run c' ρ' k' ∧ NS.cost tbl.length c = NS.cost tbl.length c' := by
      cases hr with
      | same => exact ⟨_, _, _, rfl, rfl⟩
      | run _ hok _ _ => exact ⟨_, _, _, rfl, cost_inC _ hok⟩
    rcases rel_step (tbl := tbl) hr m with ⟨h1, -⟩ | ⟨s', t', m', h1, h2, h3⟩
    · cases h1.symm.trans hs
    · cases h1.symm.trans hs
      obtain ⟨t₁, g1, g2⟩ := ih h3
      exact ⟨t₁, hc ▸ .step h2 g1, g2⟩

/-- **G_mem for P, with a number.** N bounds the price of every word run of the program that has the words in its code; the machine takes at most 3 steps more. -/
theorem compile_x86_steps_fn {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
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
    {N : Nat} (hB : NS.Cheap (optT (lower2T Γ₀ e []).2) N (.run (optC (lower2T Γ₀ e []).1) ρw₀ [], m))
    {A E F n : Nat} (hroom : RT.roomy A E F T P n = true) (hn : (ρw₀ ++ xs).length = n)
    (hEnv : 8 * E ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (F + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm, mm ≤ N + 3 ∧
      ∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧
        Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R := by
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  intro a σ' w hs hw'
  obtain ⟨k, ws, m', hrun, hv, hl', hm', hR'⟩ :=
    VIRC.B.compile_refines_mem_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc a σ' w hs hw'
  have cond := opt_conditions (L := L) (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hT h0 hlive
    (fun k W₁ hk => S3.B.word_no_fault Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hP hk) hrun
  have hopt := opt_run hrun (by simp)
  simp only [img, List.map_nil] at hopt
  rw [← hT', ← hPin] at cond hopt hB
  have hrel : Rel xs (.run (inC xs ρw₀.length P) ρw₀ []) (.run P (ρw₀ ++ xs) []) := .run rfl hPok (.inl rfl) (.nil 0)
  obtain ⟨t, ht, hct⟩ := hB _ _ hopt
  obtain ⟨t₁, hc, hend⟩ := rel_wc hct hrel
  cases hend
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
    ⟨mm, hmm, hR⟩ | ⟨j, Wr, hW, hr⟩
  · exact ⟨mm, by omega, ws, m', hR, hv, hl', hm', hR'⟩
  · exact absurd hr (RT.roomy_noRes hroom hn hEnv hStk j Wr hW)

end Brownfield.PA

#print axioms Brownfield.PA.cost_inC
#print axioms Brownfield.PA.compile_x86_steps_fn
