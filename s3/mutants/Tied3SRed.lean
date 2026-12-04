/-
  RED CONTROL, two counted mutations: (m1) code = stOvf in drv_iter_tiedS's tie; (m2) k + 4 in compile_x86_tiedS's clause (2).
  O95 compiler, E-C3 (row 663, vir's 157th head; moved ahead of row 657 (c) by the helm's WRONG-IF): the TIED forms in CONTAINMENT
  form. `compile_x86_tied` keeps `compile_x86`'s equality premise `hp`, so it ties single-call programs only (paper's NOTE 3), and the
  driver theorems need a program that CONTAINS lower3's code and the loop. Made from the tree's own text at 9712e67 by counted
  replacement (Cross3's lift3, Tied3's two theorems, DriverS's drv_iterS); nothing proved is edited.
-/
import S3.Tied3
import S3.DriverS

namespace S3
open VIRC VIRL1 VIRL2 X86

/-- **lift3S.** `lift3` with `hsub` (p CONTAINS lower3's code) for `hp`. Under S3's premises and S2's SRel at main's start, a k-step word run from that start is matched by a machine run
    of at least k + 3 steps ending R3-related to the reached word state, or by RES at some reached word state whose `ResWhy`
    holds. (A restatement of `s3_refines_from_s2` whose RES side keeps only what the cross-stage statement reads.) -/
theorem lift3S {ilen : X86.Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    {lay : Int → W} {τfin : VIRL2.Ty₂} {I₀ : St × VIRL2.Store}
    (hCdef : C = ctxOf ilen tbl main base) (hsub : ∀ a i, (lower3 ilen tbl main base).at? a = some i → p.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hT64 : tbl.length < 2 ^ 64)
    (hNm : needW main ≤ L.bufN) (hNt : ∀ e ∈ tbl, needW e.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {ρ₀ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hrip : s.rip = base)
    (h0 : SRel tbl lay τfin I₀ (.run main ρ₀ [], wm)) (hlive : ∀ a, VIRBridge.Live I₀.2 lay a → L.live a)
    {k : Nat} {Wf : WSt × WMem} (hrun : WN tbl k (.run main ρ₀ [], wm) Wf) :
    ∃ m, (k + 3 ≤ m ∧ R3 C p L Wf (runP p m s)) ∨
      (∃ j Wr, WN tbl j (.run main ρ₀ [], wm) Wr ∧ ResWhy L Wr.1 ∧ ResExit L (runP p m s)) := by
  obtain ⟨m, h | ⟨Wr, -, j, hj, -, hwhy, hres, -⟩⟩ :=
    s3_refines_from_s2S (b := true) hCdef hsub hC hb hT64 hNm hNt hL hcanon hretc hstub hD hrip h0 hlive
      (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hrun
  · exact ⟨m, .inl h⟩
  · exact ⟨m, .inr ⟨j, Wr, hj, hwhy, hres⟩⟩

/-- **compile_x86_tiedS (E-C3).** `compile_x86_tied` with `hsub` for `hp`: `compile_x86` with every clause's word state REACHED by the compiled program's word run from its start
(k word steps, k + 3 ≤ mm machine steps), and with clause (1)'s final word memory related to the final source store
(`Layout σ' lay ∧ MemRel lay σ' m'`). RES as in `compile_x86`. -/
theorem compile_x86_tiedS {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasType₂ Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOf ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base)
    (hsub : ∀ a i, (lower3 ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base).at? a = some i → p.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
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
        k + 4 ≤ mm ∧ R3 C p L W' (runP p mm s)) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) ∧
    (∀ n S, SrcN n (instL 0 vs e, σ) S → ∃ mm,
      (∃ k W', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) W' ∧ (n ≤ k ∨ W'.1 = .ovf) ∧
        k + 3 ≤ mm ∧ R3 C p L W' (runP p mm s)) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) := by
  have h0 := s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  have lift := fun {k} {Wf} (hrun : WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wf) =>
    lift3S (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hD hrip h0 hlive hrun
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

/-- **compile_x86_noovfS (E-C3).** `compile_x86_noovf` with `hsub` for `hp`: Under `SrcInRange` (every configuration the source run reaches evaluates its head's atoms in range: C4 (b)'s
condition, on the SOURCE), `compile_x86_tied` with NO overflow disjunct: a finishing source run ends at DONE with related words and
memory, a faulting one at FAULT, and n source steps are matched by a word run of at least n steps, each tied and each R3-related
at the machine; or RES. -/
theorem compile_x86_noovfS {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasType₂ Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOf ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base)
    (hsub : ∀ a i, (lower3 ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base).at? a = some i → p.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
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
  obtain ⟨c1, c2, c3⟩ := compile_x86_tiedS Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hCdef hsub hC hb hNm hNt hL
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

-- from s3/S3/DriverS.lean (drv_iterS) at 9712e67: + hsrc; the OVF branch refuted by compile_noovf; the RES exit tied
open VIRL1 VIRL2 in
/-- **drv_iter_tiedS, one driver iteration, TIED (E-C3's driver form).** `drv_iterS` under `SrcInRange`, its exit TIED: at X the
    status is RES and the word run from the iteration's start reaches a state whose `ResWhy` holds (no OVF exit). A ⟶₂ run of a step-shaped e from σ returning its capability, at a store related to the
    machine at the loop head: the machine reaches the head again with the returned words as the next arguments (related at σ₁),
    or leaves the loop at X with a status other than DONE. -/
theorem drv_iter_tiedS (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
    (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true) (hT : (lower2T [tcap] e []).2.length < 2 ^ 64) {p : Int} {σ σ₁ : Store}
    (hs : Steps₂ (instL 0 [(Atom.const (.cap p) : Atom₂)] e, σ) (.ret (.const (.cap p)), σ₁))
    {lay : Int → W} {m : WMem} {ρw : List W}
    (he : EnvRel (lower2T [tcap] e []).2 lay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw)
    (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {P : Program} {L : Lay3} {H X : W}
    (hCdef : C = ctxOf ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base)
    (hsub : ∀ a i, (lower3 ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base).at? a = some i → P.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T [tcap] e []).2 (lower2T [tcap] e []).1) < 2 ^ 64)
    (hNm : needW (lower2T [tcap] e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [tcap] e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    (hcode : CodeAt C P H (loopCode base L.env0 X H)) (hbase : canonical base = true) (hX : canonical X = true)
    (hH : canonical H = true) (hret : L.ret0 = H + 5) (hN : 2 ≤ L.bufN) (hE : L.env0.toNat + 8 * 2 ≤ L.envTop.toNat)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {s : Cpu} (hA : AtHead L H ρw m s)
    (hsrc : SrcInRange (instL 0 [(Atom.const (.cap p) : Atom₂)] e, σ)) :
    ∃ n, (∃ ρw' m', AtHead L H ρw' m' (runP P n s) ∧
        EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw' ∧
        Layout σ₁ lay ∧ MemRel lay σ₁ m') ∨
      (∃ code, code ≠ 0 ∧ (runP P n s).rip = X ∧ (runP P n s).stopped = false ∧ rd (runP P n s).mem L.cb = code ∧
        code = stOvf ∧ ∃ j Wr, WN (lower2T [tcap] e []).2 j (.run (lower2T [tcap] e []).1 ρw [], m) Wr ∧ ResWhy L Wr.1) := by
  obtain ⟨hDC, hrip1⟩ := head_call hL hA (by rw [hA.rip]; exact hcode) hbase hret
  have h0 := s2_init [tcap] [true] e tcap ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw hty hw hf hok he hl hm
  have hcT : CodeAt C P L.ret0 (loopTail L.env0 X H) := by
    have h1 : CodeAt C P H (.callA base :: loopTail L.env0 X H) := hcode
    have h2 := codeAt_tail h1
    simp only [AI.size] at h2
    rw [hret]; exact h2
  have r1 : ∀ k, runP P (1 + k) s = runP P k (stepP P s) := fun k => by rw [Nat.add_comm]; rfl
  rcases compile_refines_mem [tcap] [true] e tcap [.const (.cap p)] ρw hty hw hf hok rfl (good_cap1 p) hT he hl hm
      _ σ₁ _ hs rfl with ⟨k, ws, m₁, hWN, hv, hl₁, hm₁⟩ | ⟨k, W', hWN, hov⟩
  · have he₁ : EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ws := by
      have := EnvRel.cons (ρw := []) hv .nil
      simpa using this
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, hj, -, hwhy, hres, hcmr⟩⟩ :=
      s3_refines_from_s2S (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN
    · obtain ⟨hRet, hcm, -, hbuf⟩ := hR3
      cases hv with
      | cap hRp =>
        obtain ⟨w, hw', hAt⟩ := after_done hL hRet hcm hbuf (by rw [hRet.2.1]; exact hcT) hX hH hN hE hA.stk
        exact ⟨1 + mm + 10, .inl ⟨_, m₁, by rw [runP_add, r1, hw']; exact hAt, he₁, hl₁, hm₁⟩⟩
    · obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hres hcmr (by rw [hres.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨stRes, by decide, by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb, rfl, j, Wr, hj, hwhy⟩⟩
  · exact absurd hov (compile_noovf [tcap] [true] e tcap [.const (.cap p)] ρw hty hw hf hok rfl (good_cap1 p) hT he hl hm
      hsrc k W' hWN)

end S3

#print axioms S3.lift3S
#print axioms S3.compile_x86_tiedS
#print axioms S3.compile_x86_noovfS
#print axioms S3.drv_iter_tiedS
