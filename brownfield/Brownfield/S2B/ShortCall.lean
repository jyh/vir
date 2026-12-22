/-
  row 1112 (PREDICTIONS-CARES-SHORT, SY1): A CALL WITH A BUFFER THAT IS TOO SHORT, FROM THE SOURCE TO THE MACHINE, for the program that the compiler makes without bounds checks. No program is named.
  LenBlind.lean's `blind_x86` asks three things of the longer call's run: `StepOk` at each state, room, and an end that is no fault and no overflow. Here the compiler's older theorems give the first and the third.
  - `wn_end`: a run that ends in `done` met no fault and no overflow on its way, for a step has one outcome.
  - `compile_x86_short`: the source runs to a value with the LONGER lengths ρw₁; the machine calls the program with the lengths ρw₀; it comes to its caller with that value and with the memory of the source's last store.
  What it does NOT say: anything of cells that the source's store does not hold (`hlive`: they are what the layout calls live). So nothing of an overflow that reaches the program's own stack, environment or work cells.
-/
import Brownfield.LenBlind
import Brownfield.S2B.ComposeMemT

namespace Brownfield.LB
open VIRC X86 S3

/-- A run that ends in `done` has met no fault and no overflow. -/
theorem wn_end {tbl : Table} {n : Nat} {X : WSt × WMem} {ws : List W} {m : WMem} (h : WN tbl n X (.done ws, m)) :
    ∀ j W₁, WN tbl j X W₁ → W₁.1 ≠ .fault ∧ W₁.1 ≠ .ovf := by
  intro j W₁ hj
  obtain ⟨-, hr⟩ := VIRC.WN.det_stuck h (show stepW tbl (.done ws, m) = none from rfl) hj
  obtain ⟨w, m₁⟩ := W₁
  constructor
  · intro e
    have e' : w = .fault := e
    subst e'
    have h2 := (VIRC.WN.from_stopped hr (show stepW tbl (.fault, m₁) = none from rfl)).2
    cases h2
  · intro e
    have e' : w = .ovf := e
    subst e'
    have h2 := (VIRC.WN.from_stopped hr (show stepW tbl (.ovf, m₁) = none from rfl)).2
    cases h2

end Brownfield.LB

namespace S3.B.G
open VIRC VIRL1 VIRL2 X86
open Brownfield.LB (Sh RelL okT shC leL blind_x86 wn_end)

/-- **`compile_x86_short`.** ρw₁ are the words of the call that the source speaks of, each buffer with room for what is written; ρw₀ are those that the machine passes, equal but for lengths. If the reading says that no length reaches a value (`hbl`, `hsh`), the program without checks, called with ρw₀, returns what the source returns with ρw₁, with the source's last store in the live cells. -/
theorem compile_x86_short {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ ρw₁ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₁) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOfU ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base)
    (hp : p = lower3u ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1) < 2 ^ 64)
    (hNm : needW (lower2T Γ₀ e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T Γ₀ e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L ρw₀ m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a)
    (hsrc : SrcInRange (instL 0 vs e, σ))
    {S : Brownfield.LB.Sig} {τs r R : List Sh} (hbl : okT S (lower2T Γ₀ e []).2 = true) (hρ : RelL τs ρw₀ ρw₁)
    (hsh : shC S (lower2T Γ₀ e []).1 τs = some r) (hr : leL r R = true)
    (hroom : ∀ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₁ [], m) Wr → ¬ ResWhy L Wr.1) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm ws ws' m',
      R3 C p L (.done ws, m') (runP p mm s) ∧ RelL R ws ws' ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws' ∧
        Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R := by
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₁ hty hw hf hok he hl hm
  intro a σ' w hs hw'
  obtain ⟨k, ws', m', hrun, hv, hl', hm', hR'⟩ :=
    VIRC.B.compile_refines_mem_noovf Γ₀ Δ₀ e τ vs ρw₁ hty hw hf hok hlen hg hT he hl hm hsrc a σ' w hs hw'
  have hsem : ∀ j W₁, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₁ [], m) W₁ → StepSem L W₁.1 := by
    intro j W₁ hj
    rcases S3.B.srel_reach_R hT hj h0 with ⟨I₁, h1, h2⟩ | ht
    · exact S3.B.stepSem_of_srel hT h1 (fun a ha => hlive a (live_of_R h2 a ha))
    · obtain ⟨w₁, m₁⟩ := W₁
      rcases ht with ht | ht <;> (simp only at ht; subst ht; trivial)
  obtain ⟨ws, N, hW, hR3⟩ := blind_x86 hCdef hp hC hb hT hL hcanon hretc hstub hD hrip hbl hρ hsh hr hrun
    (fun j W₁ hj => stepOk_of (needOk_run hNt hj ⟨hNm, by simp⟩) (hsem j W₁ hj)) hroom (wn_end hrun)
  exact ⟨N, ws, ws', m', hR3, hW, hv, hl', hm', hR'⟩

end S3.B.G

#print axioms Brownfield.LB.wn_end
#print axioms S3.B.G.compile_x86_short
