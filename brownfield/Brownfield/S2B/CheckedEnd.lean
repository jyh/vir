/-
  row 1077, object 1 (PREDICTIONS-SUDO-P1-CHECKED): THE TWO ENDS OF A PROGRAM THAT IS COMPILED WITH BOUNDS CHECKS, WITH ITS MEMORY. Names no program.
  `S3.B.compile_x86` says that a source run that faults ends at the machine in FAULT, in OVF or out of room, and nothing of the memory. Here:
  - Part 1, S1: `match_fault_at`, `match_fault` with the store named (its proof is S1.lean's, copied by a script); `fault_transfer`: if two accepted terms have ONE S1 term and the first faults, then so does the second, at the same store.
  - Part 2, S2: `compile_fault_mem`: the word run ends in `.fault`, and its memory is that of the store at which the source faulted; no OVF end, given `SrcInRange`.
  - Part 3, x86: `compile_x86_checked_mem` (ComposeMemT.lean's `compile_x86_mem` over `lower3`, one premise less) and `compile_x86_checked_fault`; `readback_cell_fault`.
-/
import Brownfield.S2B.ReadBackT
import Brownfield.NoStick
import Brownfield.S3T.Cross3

namespace Brownfield.CHK
open VIRC VIRL1 VIRL2

/-! ## 1. S1: the store at a fault, and two terms with one S1 term -/

/-- A source state that faults is matched by a stuck state of the S1 machine AT THE SAME STORE, and that state is not a bare `ret`. -/
theorem match_fault_at {I S} (hm : Match I S) (hf : Faults S) :
    ∃ n c ρ k, IRN n I (.run c ρ k, S.2) ∧ stepIR (.run c ρ k, S.2) = none ∧ ∀ o, c = .ret o → k ≠ [] := by
  cases hm with
  | mk hg hr hk =>
    rename_i c vs k fs t σ
    obtain ⟨n₀, c', k', fs', t', hn, hr', hk', hp, hl⟩ := normalize c (σ := σ) hg hr hk
    rw [← hp] at hf
    refine ⟨n₀, c', vs.map valOf, k', hn, ?_, ?_⟩
    · show stepIR (.run c' (vs.map valOf) k', σ) = none
      cases h : stepIR (.run c' (vs.map valOf) k', σ) with
      | none => rfl
      | some I₂ =>
        exfalso
        cases hr' with
        | letE _ _ => exact hl
        | ret hra =>
          rename_i o a
          cases hk' with
          | nil => exact hf.1 (by simp [plug, Tm.IsTerminal])
          | cons hfr hrest =>
            rename_i fr sf k'' fs''
            obtain ⟨τ, e₂⟩ := sf
            obtain ⟨c₂, ρ₂⟩ := fr
            simp only [stepIR, ARel.eval hra hg] at h
            cases hv : Atom.eval a with
            | none => simp [hv] at h
            | some v => exact hf.2 _ (plug_step fs'' (.pure (.letRet hv)))
        | letOp hos hck =>
          rename_i op os ck τ as e
          simp only [stepIR, ARelL.eval hos hg] at h
          cases hv : Atom.evalL as with
          | none => simp [hv] at h
          | some ws =>
            simp only [hv, Option.map_some, Option.bind_some, opIR_valOf] at h
            cases ho : opStep op ws σ with
            | none => simp [ho] at h
            | some r => exact hf.2 _ (plug_step fs' (.op hv ho))
        | app h₁ h₂ =>
          rename_i o₁ o₂ a₁ a₂
          simp only [stepIR, ARel.eval h₁ hg, ARel.eval h₂ hg] at h
          cases e1 : Atom.eval a₁ with
          | none => simp [e1] at h
          | some w =>
            cases e2 : Atom.eval a₂ with
            | none => cases w <;> simp [e1, e2, valOf] at h
            | some v =>
              cases w <;> simp [e1, e2, valOf] at h
              · exact hf.2 _ (plug_step fs' (.pure (.appLam e1 e2)))
              · exact hf.2 _ (plug_step fs' (.pure (.appFix e1 e2)))
        | ite h₀ h₁ h₂ =>
          rename_i o c₁ c₂ a e₁ e₂
          simp only [stepIR, ARel.eval h₀ hg] at h
          cases e1 : Atom.eval a with
          | none => simp [e1] at h
          | some w =>
            cases w <;> simp [e1, valOf] at h
            rename_i cb
            cases cb <;> try simp at h
            rename_i b
            cases b
            · exact hf.2 _ (plug_step fs' (.pure (.iteF e1 rfl)))
            · exact hf.2 _ (plug_step fs' (.pure (.iteT e1 rfl)))
        | case h₀ h₁ h₂ =>
          rename_i o c₁ c₂ a e₁ e₂
          simp only [stepIR, ARel.eval h₀ hg] at h
          cases e1 : Atom.eval a with
          | none => simp [e1] at h
          | some w =>
            cases w <;> simp [e1, valOf] at h
            · exact hf.2 _ (plug_step fs' (.pure (.caseL e1)))
            · exact hf.2 _ (plug_step fs' (.pure (.caseR e1)))
    · rintro o rfl rfl
      cases hk'
      cases hr'
      exact hf.1 (by simp [plug, Tm.IsTerminal])

/-- A `ret` whose atom has no value: the S1 machine is stuck at a bare `ret`. -/
theorem match_ret_at {I S} (hm : Match I S) {a : Atom₂} (hS : S.1 = .ret a) (hn : Atom.eval a = none) :
    ∃ o ρ σ, I = (.run (.ret o) ρ [], σ) ∧ stepIR I = none := by
  cases hm with
  | mk hg hr hk =>
    obtain ⟨rfl, rfl⟩ := plug_ret _ hS
    cases hk
    cases hr with
    | ret h => exact ⟨_, _, _, rfl, by simp only [stepIR, ARel.eval h hg, hn, Option.map_none]⟩

/-- The S1 machine gets stuck in one state only. -/
theorem stuck_eq {n₁ n₂ : Nat} {s t₁ t₂ : St × Store} (h₁ : IRN n₁ s t₁) (e₁ : stepIR t₁ = none) (h₂ : IRN n₂ s t₂) (e₂ : stepIR t₂ = none) : t₁ = t₂ := by
  obtain ⟨-, h⟩ := IRN.det_stuck h₁ e₁ h₂
  generalize n₁ - n₂ = d at h
  cases h with
  | refl => rfl
  | step hs _ => rw [e₂] at hs; cases hs

/-- **Two accepted terms with one S1 term fault together, at the same store.** (The compiler takes a typed twin of the term that the claims are about.) -/
theorem fault_transfer {e₁ e₂ : Tm₂} (h₁ : Fragment.ok e₁ = true) (h₂ : Fragment.ok e₂ = true) (hl : lowerT e₁ = lowerT e₂) {σ : Store} {S : Config}
    (hs : Steps₂ (e₁, σ) S) (hf : Faults S) : ∃ S', Steps₂ (e₂, σ) S' ∧ Faults S' ∧ S'.2 = S.2 := by
  obtain ⟨n, hn⟩ := SrcN.of_steps hs
  obtain ⟨m, I, -, hI, hm⟩ := sim_n hn (match_init e₁ h₁ σ)
  obtain ⟨n', c, ρ, k, h', hst, hnr⟩ := match_fault_at hm hf
  have hR := IRN.trans hI h'
  rw [hl] at hR
  rcases src_classify (e₂, σ) (m + n' + 1) with ⟨c', hc'⟩ | ⟨j, c', -, hc', hns⟩
  · obtain ⟨m', I', hle, hI', -⟩ := sim_n hc' (match_init e₂ h₂ σ)
    have := (IRN.det_stuck hR hst hI').1
    omega
  · obtain ⟨m', I', -, hI', hm'⟩ := sim_n hc' (match_init e₂ h₂ σ)
    by_cases hterm : c'.1.IsTerminal
    · exfalso
      obtain ⟨tm, σc⟩ := c'
      cases tm
      case ret a =>
        cases hv : Atom.eval a with
        | some w =>
          have hd := match_ret hm' (a := a) rfl hv
          obtain ⟨-, hr⟩ := IRN.det_stuck hR hst (IRN.trans hI' (.step hd (.refl _)))
          have := Brownfield.IRN.from_done hr
          cases this
        | none =>
          obtain ⟨o, ρ', σ', rfl, hst'⟩ := match_ret_at hm' rfl hv
          have := stuck_eq hR hst hI' hst'
          cases this
          exact hnr o rfl rfl
      all_goals simp [Tm.IsTerminal] at hterm
    · have hf' : Faults c' := ⟨hterm, hns⟩
      obtain ⟨n'', c₂, ρ₂, k₂, h'', hst₂, -⟩ := match_fault_at hm' hf'
      have := stuck_eq hR hst (IRN.trans hI' h'') hst₂
      exact ⟨c', SrcN.to_steps hc', hf', (congrArg Prod.snd this).symm⟩

end Brownfield.CHK

namespace VIRC.B
open VIRL1 VIRL2

/-! ## 2. S2: the word machine at the fault -/

/-- The step into `.fault` writes nothing. -/
theorem stepW_fault_mem {T : Table} {s : WSt} {m m' : WMem} (h : stepW T (s, m) = some (.fault, m')) : m' = m := by
  cases s with
  | run c ρ k =>
    cases c with
    | ret o =>
      simp only [stepW] at h
      split at h <;> simp_all
    | _ => simp only [stepW] at h; (repeat' split at h) <;> simp_all
  | _ => simp [stepW] at h

/-- **A source run that faults, with the memory:** the word run ends in `.fault`, and its memory is related to the store at which the source stands. -/
theorem compile_fault_mem {lay σ m} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂) (vs : List Atom₂)
    (ρw₀ : List W) (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true)
    (hok : Tm.ok2 e = true) (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    (hsrc : SrcInRange (instL 0 vs e, σ)) :
    ∀ S, Steps₂ (instL 0 vs e, σ) S → Faults S →
      ∃ k m', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) (.fault, m') ∧ Layout S.2 lay ∧ MemRel lay S.2 m' ∧ S.2.R = σ.R := by
  intro S hs hS
  have hS1 : Match (.run (lowerT e) (vs.map valOf) [], σ) (instL 0 vs e, σ) := by
    have hr := lowerT_rel e (n := 0 + vs.length) (by rw [hlen]; simpa using hw) hf
    have := TRel.inst vs 0 (env := []) hg.closed (by simp [Closed]) hr
    rw [List.append_nil] at this
    exact Match.mk (k := []) (fs := []) (σ := σ) hg this .nil
  obtain ⟨n, hn⟩ := SrcN.of_steps hs
  obtain ⟨j, I, -, hI, hmI⟩ := sim_n hn hS1
  obtain ⟨n', c, ρ, k, h', hst, -⟩ := Brownfield.CHK.match_fault_at hmI hS
  have h0 := s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  have hno := compile_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc
  obtain ⟨j', W', hW', r⟩ := s2_run_R hT h0 (IRN.trans hI h')
  rcases r with ⟨-, hrel, hRI⟩ | ⟨-, hov⟩
  · have hLM : Layout S.2 lay ∧ MemRel lay S.2 W'.2 := by
      cases hrel with
      | run _ _ hl' hm' => exact ⟨hl', hm'⟩
    rcases sim2_step hT hrel with ⟨-, W'', hst', hfo⟩ | ⟨I', hI', -⟩
    · have hrun : WN (lower2T Γ₀ e []).2 (j' + 1) (.run (lower2T Γ₀ e []).1 ρw₀ [], m) W'' := by simpa using WN.trans hW' (.step hst' (.refl _))
      rcases hfo with hfo | hov
      · obtain ⟨st, mW⟩ := W'
        obtain ⟨st'', m''⟩ := W''
        simp only at hfo
        subst hfo
        obtain rfl := stepW_fault_mem hst'
        exact ⟨j' + 1, _, hrun, hLM.1, hLM.2, hRI⟩
      · exact absurd hov (hno _ _ hrun)
    · rw [hst] at hI'; cases hI'
  · exact absurd hov (hno j' W' hW')

end VIRC.B

namespace S3.B.G
open VIRC VIRL1 VIRL2 X86

/-! ## 3. x86: the lowering with checks -/

/-- **The first end:** a source run that returns, whatever other inputs do. No premise that the source is safe. -/
theorem compile_x86_checked_mem {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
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
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧
        Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s)) := by
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  intro a σ' w hs hw'
  obtain ⟨k, ws, m', hrun, hv, hl', hm', hR'⟩ :=
    VIRC.B.compile_refines_mem_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc a σ' w hs hw'
  obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := lift3 (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hCdef hp hC hb hT hNm hNt hL hcanon
    hretc hstub hD hrip h0 hlive hrun
  · exact ⟨mm, .inl ⟨ws, m', hR, hv, hl', hm', hR'⟩⟩
  · exact ⟨mm, .inr hr⟩

/-- **The second end:** a source run that faults. The machine is back at its caller with the status FAULT, and its memory is the store's at which the source stood. -/
theorem compile_x86_checked_fault {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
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
    ∀ S, Steps₂ (instL 0 vs e, σ) S → Faults S → ∃ mm,
      (∃ m', R3 C p L (.fault, m') (runP p mm s) ∧ Layout S.2 lay ∧ MemRel lay S.2 m' ∧ S.2.R = σ.R) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s)) := by
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  intro S hs hS
  obtain ⟨k, m', hrun, hl', hm', hR'⟩ := VIRC.B.compile_fault_mem Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc S hs hS
  obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := lift3 (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hCdef hp hC hb hT hNm hNt hL hcanon
    hretc hstub hD hrip h0 hlive hrun
  · exact ⟨mm, .inl ⟨m', hR, hl', hm', hR'⟩⟩
  · exact ⟨mm, .inr hr⟩

/-- **readback_cell_fault.** At a FAULT end, a cell of the store at which the source stood reads back from the CPU's memory at its layout address. -/
theorem readback_cell_fault {C : Ctx3} {p : Program} {L : Lay3} {m' : WMem} {s : Cpu} {lay : Int → W}
    {σ σ' : VIRL2.Store} (hR3 : R3 C p L (.fault, m') s) (hm : MemRel lay σ' m') (hRR : σ'.R = σ.R)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {q : Int} {n : Nat} (hq : σ'.R.lookup q = some n)
    {i : Nat} (hi : i < n) {v : Int} (hv : σ'.H.lookup (q + (i : Int)) = some v) :
    s.mem.readN (cellAddr (lay q) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 v := by
  simp only [R3] at hR3
  obtain ⟨-, -, -, -, hrep⟩ := hR3
  have hq0 : σ.R.lookup q = some n := by rw [← hRR]; exact hq
  rw [hrep _ (hlive _ ⟨q, n, i, hq0, hi, rfl⟩)]
  exact hm q n hq i hi v hv

end S3.B.G

#print axioms Brownfield.CHK.match_fault_at
#print axioms Brownfield.CHK.fault_transfer
#print axioms VIRC.B.compile_fault_mem
#print axioms S3.B.G.compile_x86_checked_mem
#print axioms S3.B.G.compile_x86_checked_fault
#print axioms S3.B.G.readback_cell_fault
