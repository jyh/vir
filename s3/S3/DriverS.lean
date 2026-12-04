/-
  O95 compiler, E-C2 (the 154th vir head's refuter pass, 2026-12-03): the s3 DRIVER theorems in CONTAINMENT form.
  `drv_iter`, `driver_x86`, `drv_iter_R`, `driver_x86_R` and `drv_iter_N` assume both `P = lower3 …` and the driver loop at H
  in that same P, which no program meets (lower3 emits no driver loop), so they are VACUOUS. Each is re-stated here with
  `hsub` (P CONTAINS lower3's code, as `compile_x86S` already does) in place of `hP`, by replacement over its 1cc677e text;
  the proofs are the originals with `s3_refines_from_s2S (b := true)`. Nothing proved is edited.
-/
import S3.Driver3
import S3.SrcR
import S3.DriverN
import S3.Contain

namespace S3
open VIRC X86

-- ported from s3/S3/Driver3.lean:252-311 at 1cc677e (drv_iter), hP → hsub, s3_refines_from_s2 → s3_refines_from_s2S
open VIRL1 VIRL2 in
/-- **drv_iterS, one driver iteration.** A ⟶₂ run of a step-shaped e from σ returning its capability, at a store related to the
    machine at the loop head: the machine reaches the head again with the returned words as the next arguments (related at σ₁),
    or leaves the loop at X with a status other than DONE. -/
theorem drv_iterS (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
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
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {s : Cpu} (hA : AtHead L H ρw m s) :
    ∃ n, (∃ ρw' m', AtHead L H ρw' m' (runP P n s) ∧
        EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw' ∧
        Layout σ₁ lay ∧ MemRel lay σ₁ m') ∨
      (∃ code, code ≠ 0 ∧ (runP P n s).rip = X ∧ (runP P n s).stopped = false ∧ rd (runP P n s).mem L.cb = code) := by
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
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, -, -, -, hres, hcmr⟩⟩ :=
      s3_refines_from_s2S (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN
    · obtain ⟨hRet, hcm, -, hbuf⟩ := hR3
      cases hv with
      | cap hRp =>
        obtain ⟨w, hw', hAt⟩ := after_done hL hRet hcm hbuf (by rw [hRet.2.1]; exact hcT) hX hH hN hE hA.stk
        exact ⟨1 + mm + 10, .inl ⟨_, m₁, by rw [runP_add, r1, hw']; exact hAt, he₁, hl₁, hm₁⟩⟩
    · obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hres hcmr (by rw [hres.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨stRes, by decide, by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb⟩⟩
  · obtain ⟨st, m'⟩ := W'
    simp only at hov; subst hov
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, -, -, -, hres, hcmr⟩⟩ :=
      s3_refines_from_s2S (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN
    · obtain ⟨hRet, hcm⟩ := hR3
      obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hRet hcm (by rw [hRet.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨stOvf, by decide, by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb⟩⟩
    · obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hres hcmr (by rw [hres.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨stRes, by decide, by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb⟩⟩

set_option maxHeartbeats 1000000 in

-- ported from s3/S3/Driver3.lean:312-350 at 1cc677e (driver_x86), hP → hsub, s3_refines_from_s2 → s3_refines_from_s2S
open VIRL1 VIRL2 in
/-- **driver_x86S, the driver at the x86 machine (C0 (a); DECLARATIONS-DRIVER Addendum 4).** For a step-shaped e and k chained ⟶₂
    runs `IterRel e p k σ σ'`, from a machine at the loop head whose argument words and memory are related to σ: the machine reaches
    the head again after all k iterations with its memory related to σ', or some iteration leaves the loop at X with a status
    other than DONE (FAULT, OVF or RES). Premises: the compiler's on e, S3's on `lower3` and the layout, the loop's code at H, and
    L.live covering the live cells of every store the iteration reaches. Names no program. -/
theorem driver_x86S (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
    (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true) (hT : (lower2T [tcap] e []).2.length < 2 ^ 64) {p : Int}
    {lay : Int → W} {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {P : Program} {L : Lay3} {H X : W}
    (hCdef : C = ctxOf ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base)
    (hsub : ∀ a i, (lower3 ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base).at? a = some i → P.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T [tcap] e []).2 (lower2T [tcap] e []).1) < 2 ^ 64)
    (hNm : needW (lower2T [tcap] e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [tcap] e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    (hcode : CodeAt C P H (loopCode base L.env0 X H)) (hbase : canonical base = true) (hX : canonical X = true)
    (hH : canonical H = true) (hret : L.ret0 = H + 5) (hN : 2 ≤ L.bufN) (hE : L.env0.toNat + 8 * 2 ≤ L.envTop.toNat) :
    ∀ {k : Nat} {σ σ' : Store}, IterRel e p k σ σ' →
      (∀ i σ'', IterRel e p i σ σ'' → ∀ a, VIRBridge.Live σ'' lay a → L.live a) →
      ∀ {m : WMem} {ρw : List W} {s : Cpu},
      EnvRel (lower2T [tcap] e []).2 lay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw →
      Layout σ lay → MemRel lay σ m → AtHead L H ρw m s →
      ∃ n, (∃ ρw' m', AtHead L H ρw' m' (runP P n s) ∧ Layout σ' lay ∧ MemRel lay σ' m') ∨
        (∃ code, code ≠ 0 ∧ (runP P n s).rip = X ∧ (runP P n s).stopped = false ∧ rd (runP P n s).mem L.cb = code) := by
  intro k σ σ' hI
  induction hI with
  | zero σ =>
    intro _ m ρw s _ hl hm hA
    exact ⟨0, .inl ⟨ρw, m, hA, hl, hm⟩⟩
  | succ hs hrest ih =>
    rename_i k₀ σ₀ σ₁ σ₂
    intro hlv m ρw s he hl hm hA
    obtain ⟨n₁, ⟨ρw', m', hA', he', hl', hm'⟩ | hx⟩ :=
      drv_iterS e hty hw hf hok hT hs he hl hm hCdef hsub hC hb hNm hNt hL hcanon hretc hstub hcode hbase hX hH hret hN hE
        (hlv 0 σ₀ (.zero σ₀)) hA
    · obtain ⟨n₂, r⟩ := ih (fun i σ'' h => hlv (i + 1) σ'' (.succ hs h)) he' hl' hm' hA'
      exact ⟨n₁ + n₂, by rw [runP_add]; exact r⟩
    · exact ⟨n₁, .inr hx⟩

-- ported from s3/S3/SrcR.lean:77-136 at 1cc677e (drv_iter_R), hP → hsub, s3_refines_from_s2 → s3_refines_from_s2S
open VIRL1 VIRL2 in
/-- **drv_iter_RS.** `drv_iterS` with σ₁.R = σ.R in its continue branch (Addendum 6). A ⟶₂ run of a step-shaped e from σ returning its capability, at a store related to the
    machine at the loop head: the machine reaches the head again with the returned words as the next arguments (related at σ₁),
    or leaves the loop at X with a status other than DONE. -/
theorem drv_iter_RS (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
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
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {s : Cpu} (hA : AtHead L H ρw m s) :
    ∃ n, (∃ ρw' m', AtHead L H ρw' m' (runP P n s) ∧
        EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw' ∧
        Layout σ₁ lay ∧ MemRel lay σ₁ m' ∧ σ₁.R = σ.R) ∨
      (∃ code, code ≠ 0 ∧ (runP P n s).rip = X ∧ (runP P n s).stopped = false ∧ rd (runP P n s).mem L.cb = code) := by
  obtain ⟨hDC, hrip1⟩ := head_call hL hA (by rw [hA.rip]; exact hcode) hbase hret
  have h0 := s2_init [tcap] [true] e tcap ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw hty hw hf hok he hl hm
  have hcT : CodeAt C P L.ret0 (loopTail L.env0 X H) := by
    have h1 : CodeAt C P H (.callA base :: loopTail L.env0 X H) := hcode
    have h2 := codeAt_tail h1
    simp only [AI.size] at h2
    rw [hret]; exact h2
  have r1 : ∀ k, runP P (1 + k) s = runP P k (stepP P s) := fun k => by rw [Nat.add_comm]; rfl
  rcases compile_refines_mem_R [tcap] [true] e tcap [.const (.cap p)] ρw hty hw hf hok rfl (good_cap1 p) hT he hl hm
      _ σ₁ _ hs rfl with ⟨k, ws, m₁, hWN, hv, hl₁, hm₁, hR₁⟩ | ⟨k, W', hWN, hov⟩
  · have he₁ : EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ws := by
      have := EnvRel.cons (ρw := []) hv .nil
      simpa using this
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, -, -, -, hres, hcmr⟩⟩ :=
      s3_refines_from_s2S (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN
    · obtain ⟨hRet, hcm, -, hbuf⟩ := hR3
      cases hv with
      | cap hRp =>
        obtain ⟨w, hw', hAt⟩ := after_done hL hRet hcm hbuf (by rw [hRet.2.1]; exact hcT) hX hH hN hE hA.stk
        exact ⟨1 + mm + 10, .inl ⟨_, m₁, by rw [runP_add, r1, hw']; exact hAt, he₁, hl₁, hm₁, hR₁⟩⟩
    · obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hres hcmr (by rw [hres.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨stRes, by decide, by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb⟩⟩
  · obtain ⟨st, m'⟩ := W'
    simp only at hov; subst hov
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, -, -, -, hres, hcmr⟩⟩ :=
      s3_refines_from_s2S (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN
    · obtain ⟨hRet, hcm⟩ := hR3
      obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hRet hcm (by rw [hRet.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨stOvf, by decide, by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb⟩⟩
    · obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hres hcmr (by rw [hres.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨stRes, by decide, by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb⟩⟩

set_option maxHeartbeats 1000000 in

-- ported from s3/S3/SrcR.lean:137-175 at 1cc677e (driver_x86_R), hP → hsub, s3_refines_from_s2 → s3_refines_from_s2S
open VIRL1 VIRL2 in
/-- **driver_x86_RS.** `driver_x86S` with L.live covering the START store only (DECLARATIONS-DRIVER Addendum 6). For a step-shaped e and k chained ⟶₂
    runs `IterRel e p k σ σ'`, from a machine at the loop head whose argument words and memory are related to σ: the machine reaches
    the head again after all k iterations with its memory related to σ', or some iteration leaves the loop at X with a status
    other than DONE (FAULT, OVF or RES). Premises: the compiler's on e, S3's on `lower3` and the layout, the loop's code at H, and
    L.live covering the live cells of every store the iteration reaches. Names no program. -/
theorem driver_x86_RS (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
    (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true) (hT : (lower2T [tcap] e []).2.length < 2 ^ 64) {p : Int}
    {lay : Int → W} {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {P : Program} {L : Lay3} {H X : W}
    (hCdef : C = ctxOf ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base)
    (hsub : ∀ a i, (lower3 ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base).at? a = some i → P.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T [tcap] e []).2 (lower2T [tcap] e []).1) < 2 ^ 64)
    (hNm : needW (lower2T [tcap] e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [tcap] e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    (hcode : CodeAt C P H (loopCode base L.env0 X H)) (hbase : canonical base = true) (hX : canonical X = true)
    (hH : canonical H = true) (hret : L.ret0 = H + 5) (hN : 2 ≤ L.bufN) (hE : L.env0.toNat + 8 * 2 ≤ L.envTop.toNat) :
    ∀ {k : Nat} {σ σ' : Store}, IterRel e p k σ σ' →
      (∀ a, VIRBridge.Live σ lay a → L.live a) →
      ∀ {m : WMem} {ρw : List W} {s : Cpu},
      EnvRel (lower2T [tcap] e []).2 lay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw →
      Layout σ lay → MemRel lay σ m → AtHead L H ρw m s →
      ∃ n, (∃ ρw' m', AtHead L H ρw' m' (runP P n s) ∧ Layout σ' lay ∧ MemRel lay σ' m') ∨
        (∃ code, code ≠ 0 ∧ (runP P n s).rip = X ∧ (runP P n s).stopped = false ∧ rd (runP P n s).mem L.cb = code) := by
  intro k σ σ' hI
  induction hI with
  | zero σ =>
    intro _ m ρw s _ hl hm hA
    exact ⟨0, .inl ⟨ρw, m, hA, hl, hm⟩⟩
  | succ hs hrest ih =>
    rename_i k₀ σ₀ σ₁ σ₂
    intro hlv m ρw s he hl hm hA
    obtain ⟨n₁, ⟨ρw', m', hA', he', hl', hm', hR'⟩ | hx⟩ :=
      drv_iter_RS e hty hw hf hok hT hs he hl hm hCdef hsub hC hb hNm hNt hL hcanon hretc hstub hcode hbase hX hH hret hN hE
        hlv hA
    · obtain ⟨n₂, r⟩ := ih (fun a ha => hlv a (live_of_R hR' a ha)) he' hl' hm' hA'
      exact ⟨n₁ + n₂, by rw [runP_add]; exact r⟩
    · exact ⟨n₁, .inr hx⟩

-- ported from s3/S3/DriverN.lean:11-60 at 1cc677e (drv_iter_N), hP → hsub, s3_refines_from_s2 → s3_refines_from_s2S
open VIRL1 VIRL2 in
/-- **drv_iter_NS.** `drv_iter_RS` with SrcInRange of the iteration's source run (DECLARATIONS-DRIVER Addendum 8): the machine reaches the
    head again (related at σ₁), or leaves the loop at X with cb = stRes. OVF is excluded by `compile_noovf`. Names no program. -/
theorem drv_iter_NS (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
    (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true) (hT : (lower2T [tcap] e []).2.length < 2 ^ 64) {p : Int} {σ σ₁ : Store}
    (hs : Steps₂ (instL 0 [(Atom.const (.cap p) : Atom₂)] e, σ) (.ret (.const (.cap p)), σ₁))
    (hsrc : SrcInRange (instL 0 [(Atom.const (.cap p) : Atom₂)] e, σ))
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
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {s : Cpu} (hA : AtHead L H ρw m s) :
    ∃ n, (∃ ρw' m', AtHead L H ρw' m' (runP P n s) ∧
        EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw' ∧
        Layout σ₁ lay ∧ MemRel lay σ₁ m' ∧ σ₁.R = σ.R) ∨
      ((runP P n s).rip = X ∧ (runP P n s).stopped = false ∧ rd (runP P n s).mem L.cb = stRes) := by
  obtain ⟨hDC, hrip1⟩ := head_call hL hA (by rw [hA.rip]; exact hcode) hbase hret
  have h0 := s2_init [tcap] [true] e tcap ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw hty hw hf hok he hl hm
  have hcT : CodeAt C P L.ret0 (loopTail L.env0 X H) := by
    have h1 : CodeAt C P H (.callA base :: loopTail L.env0 X H) := hcode
    have h2 := codeAt_tail h1
    simp only [AI.size] at h2
    rw [hret]; exact h2
  have r1 : ∀ k, runP P (1 + k) s = runP P k (stepP P s) := fun k => by rw [Nat.add_comm]; rfl
  rcases compile_refines_mem_R [tcap] [true] e tcap [.const (.cap p)] ρw hty hw hf hok rfl (good_cap1 p) hT he hl hm
      _ σ₁ _ hs rfl with ⟨k, ws, m₁, hWN, hv, hl₁, hm₁, hR₁⟩ | ⟨k, W', hWN, hov⟩
  · have he₁ : EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ws := by
      have := EnvRel.cons (ρw := []) hv .nil
      simpa using this
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, -, -, -, hres, hcmr⟩⟩ :=
      s3_refines_from_s2S (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN
    · obtain ⟨hRet, hcm, -, hbuf⟩ := hR3
      cases hv with
      | cap hRp =>
        obtain ⟨w, hw', hAt⟩ := after_done hL hRet hcm hbuf (by rw [hRet.2.1]; exact hcT) hX hH hN hE hA.stk
        exact ⟨1 + mm + 10, .inl ⟨_, m₁, by rw [runP_add, r1, hw']; exact hAt, he₁, hl₁, hm₁, hR₁⟩⟩
    · obtain ⟨v, hv', hvs, hvrip, hvcb⟩ := after_exit hres hcmr (by rw [hres.2.1]; exact hcT) hX (by decide)
      exact ⟨1 + mm + 4, .inr ⟨by rw [runP_add, r1, hv']; exact hvrip, by rw [runP_add, r1, hv']; exact hvs,
        by rw [runP_add, r1, hv']; exact hvcb⟩⟩
  · exact absurd hov (compile_noovf [tcap] [true] e tcap [.const (.cap p)] ρw hty hw hf hok rfl (good_cap1 p) hT he hl hm hsrc
      k W' hWN)

end S3

#print axioms S3.drv_iterS
#print axioms S3.driver_x86S
#print axioms S3.drv_iter_RS
#print axioms S3.driver_x86_RS
#print axioms S3.drv_iter_NS
