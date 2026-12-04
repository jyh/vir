/-
  O95 compiler, E-C1 (the 154th vir head's refuter pass, 2026-12-03): `compile_x86` restated with its word state TIED.
  `S3.compile_x86` (Cross3.lean) binds the word state W' of each clause by ∃ with no word run reaching it, so its OVF disjunct is
  met by any machine that returns OVF, and its DONE side relates no memory cell to σ'. Its proof holds the link; this file states
  it. Nothing proved is edited. Premises: exactly `compile_x86`'s; `compile_x86_noovf` adds `SrcInRange` (the source run's ints
  stay in range, C4 (b)'s condition) and has NO overflow disjunct.
-/
import S3.Cross3
import VIRC.Driver
import VIRC.NoOvfSrc

namespace S3
open VIRC VIRL1 VIRL2 X86

/-- **compile_x86_tied.** `compile_x86` with every clause's word state REACHED by the compiled program's word run from its start
(k word steps, k + 3 ≤ mm machine steps), and with clause (1)'s final word memory related to the final source store
(`Layout σ' lay ∧ MemRel lay σ' m'`). RES as in `compile_x86`. -/
theorem compile_x86_tied {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasType₂ Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOf ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base)
    (hp : p = lower3 ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1) < 2 ^ 64)
    (hNm : needW (lower2T Γ₀ e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T Γ₀ e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L ρw₀ m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) :
    (∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ k ws m', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) (.done ws, m') ∧ k + 3 ≤ mm ∧
        R3 C p L (.done ws, m') (runP p mm s) ∧ VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧
        Layout σ' lay ∧ MemRel lay σ' m') ∨
      (∃ k W', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) W' ∧ W'.1 = .ovf ∧ k + 3 ≤ mm ∧
        R3 C p L W' (runP p mm s)) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) ∧
    (∀ S, Steps₂ (instL 0 vs e, σ) S → Faults S → ∃ mm,
      (∃ k W', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) W' ∧ (W'.1 = .fault ∨ W'.1 = .ovf) ∧
        k + 3 ≤ mm ∧ R3 C p L W' (runP p mm s)) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) ∧
    (∀ n S, SrcN n (instL 0 vs e, σ) S → ∃ mm,
      (∃ k W', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) W' ∧ (n ≤ k ∨ W'.1 = .ovf) ∧
        k + 3 ≤ mm ∧ R3 C p L W' (runP p mm s)) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) := by
  have h0 := s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  have lift := fun {k} {Wf} (hrun : WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wf) =>
    lift3 (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hCdef hp hC hb hT hNm hNt hL hcanon hretc hstub hD hrip h0 hlive hrun
  obtain ⟨-, c2, c3⟩ := compile_refines Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm
  refine ⟨fun a σ' w hs hw' => ?_, fun S hs hF => ?_, fun n S hn => ?_⟩
  · rcases compile_refines_mem Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm a σ' w hs hw' with
      ⟨k, ws, m', hW, hv, hl', hm'⟩ | ⟨k, W', hW, hov⟩
    · obtain ⟨mm, ⟨hk, hR⟩ | hr⟩ := lift hW
      · exact ⟨mm, .inl ⟨k, ws, m', hW, hk, hR, hv, hl', hm'⟩⟩
      · exact ⟨mm, .inr (.inr hr)⟩
    · obtain ⟨mm, ⟨hk, hR⟩ | hr⟩ := lift hW
      · exact ⟨mm, .inr (.inl ⟨k, W', hW, hov, hk, hR⟩)⟩
      · exact ⟨mm, .inr (.inr hr)⟩
  · obtain ⟨k, W', hW, hP⟩ := c2 S hs hF
    obtain ⟨mm, ⟨hk, hR⟩ | hr⟩ := lift hW
    · exact ⟨mm, .inl ⟨k, W', hW, hP, hk, hR⟩⟩
    · exact ⟨mm, .inr hr⟩
  · obtain ⟨k, W', hW, hP⟩ := c3 n S hn
    obtain ⟨mm, ⟨hk, hR⟩ | hr⟩ := lift hW
    · exact ⟨mm, .inl ⟨k, W', hW, hP, hk, hR⟩⟩
    · exact ⟨mm, .inr hr⟩

/-- **compile_x86_noovf.** Under `SrcInRange` (every configuration the source run reaches evaluates its head's atoms in range: C4 (b)'s
condition, on the SOURCE), `compile_x86_tied` with NO overflow disjunct: a finishing source run ends at DONE with related words and
memory, a faulting one at FAULT, and n source steps are matched by a word run of at least n steps, each tied and each R3-related
at the machine; or RES. -/
theorem compile_x86_noovf {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasType₂ Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOf ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base)
    (hp : p = lower3 ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1) < 2 ^ 64)
    (hNm : needW (lower2T Γ₀ e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T Γ₀ e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L ρw₀ m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a)
    (hsrc : SrcInRange (instL 0 vs e, σ)) :
    (∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ k ws m', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) (.done ws, m') ∧ k + 3 ≤ mm ∧
        R3 C p L (.done ws, m') (runP p mm s) ∧ VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧
        Layout σ' lay ∧ MemRel lay σ' m') ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) ∧
    (∀ S, Steps₂ (instL 0 vs e, σ) S → Faults S → ∃ mm,
      (∃ k W', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) W' ∧ W'.1 = .fault ∧
        k + 3 ≤ mm ∧ R3 C p L W' (runP p mm s)) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) ∧
    (∀ n S, SrcN n (instL 0 vs e, σ) S → ∃ mm,
      (∃ k W', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) W' ∧ n ≤ k ∧
        k + 3 ≤ mm ∧ R3 C p L W' (runP p mm s)) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) := by
  have hno := compile_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc
  obtain ⟨c1, c2, c3⟩ := compile_x86_tied Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hCdef hp hC hb hNm hNt hL
    hcanon hretc hstub hD hrip hlive
  refine ⟨fun a σ' w hs hw' => ?_, fun S hs hF => ?_, fun n S hn => ?_⟩
  · obtain ⟨mm, h | ⟨k, W', hW, hov, -, -⟩ | hr⟩ := c1 a σ' w hs hw'
    · exact ⟨mm, .inl h⟩
    · exact absurd hov (hno k W' hW)
    · exact ⟨mm, .inr hr⟩
  · obtain ⟨mm, ⟨k, W', hW, hP, hk, hR⟩ | hr⟩ := c2 S hs hF
    · rcases hP with hP | hov
      · exact ⟨mm, .inl ⟨k, W', hW, hP, hk, hR⟩⟩
      · exact absurd hov (hno k W' hW)
    · exact ⟨mm, .inr hr⟩
  · obtain ⟨mm, ⟨k, W', hW, hP, hk, hR⟩ | hr⟩ := c3 n S hn
    · rcases hP with hP | hov
      · exact ⟨mm, .inl ⟨k, W', hW, hP, hk, hR⟩⟩
      · exact absurd hov (hno k W' hW)
    · exact ⟨mm, .inr hr⟩

end S3

#print axioms S3.compile_x86_tied
#print axioms S3.compile_x86_noovf
