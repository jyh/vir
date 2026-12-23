/-
  STATUS-vir row 992 (PREDICTIONS-STEPS-CRC32), step 2: what a word run of a brownfield program costs at the machine. GENERIC: names no program.
    push_tail_n, sim_mop_n   the two lemmas of s3/S3/SimMop.lean that end a step of `mop`, with their step counts; nothing else of it is copied
    cost                     the price of one word step, from its code alone, for all eight code forms (K7.TimeSim has seven)
    Fits                     no code of a run wraps round the address space, from the premise on the whole program
    WC, Cheap                a word run with its price; every run from a state costs at most B
    s3_refines_n             the machine matches a word run of price t in at most t + 3 steps
  Nothing proved is edited.
-/
import Brownfield.StepsMop
import Brownfield.S3T.Proved

namespace Brownfield.NS
open VIRC S3 X86 K7

/-! ## One step of `mop` -/

-- SimMop.lean:515, 68 lines, 3 changed
theorem push_tail_n {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {c0 c : WCode} {ρ : List W}
    {k : List (WCode × List W)} {wm : WMem} {s u : Cpu} {x : W} (hR : R3 C p L (.run c0 ρ k, wm) s)
    (hm : AgreeBuf L s.mem u.mem) (hreg : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → u.regs.get r = s.regs.get r)
    (hus : u.stopped = false) (hrdx : u.regs.get .rdx = x)
    (hc : CodeAt C p u.rip (envRoom C 1 ++ ([.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx] ++
      gen C (u.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++
        [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx]))) c))) :
    ∃ n, 0 < n ∧ ((n ≤ 7 ∧ R3 C p L (.run c (x :: ρ) k, wm) (runP p n u)) ∨
      (ResExit L (runP p n u) ∧ Common L wm (runP p n u) ∧ EnvOver L ρ k 1)) := by
  have hR0 := hR
  obtain ⟨_, _, hcom, hlo, _, _, _, _, _⟩ := hR
  have hX : s.regs.get .rbx = L.cb := hcom.2.1
  have hL := E.ok
  have hcb : rd u.mem (u.regs.get .rbx + 16) = L.envLo := by
    rw [hreg .rbx (by decide) (by decide) (by decide), hX, hm (L.cb + 16) (fun i' hi' => buf_cb_apart hL hi' (m := 2) (by decide))]
    exact hcom.2.2.1.2.1
  have h12 : u.regs.get .r12 = s.regs.get .r12 := hreg .r12 (by decide) (by decide) (by decide)
  obtain ⟨v, hv, hvs, hvm, hvreg, hvrip⟩ := envRoom_run hus hc hcb (by rw [h12]; exact hlo) (by decide)
    (canon_of_codeAt E E.res)
  by_cases hres : (s.regs.get .r12).toNat - L.envLo.toNat < 8 * 1
  · rw [h12, if_pos hres] at hvrip
    obtain ⟨y, hy, hRy, hcy, hov⟩ := res_exit E hR0 (fun a ha => by rw [hvm]; exact hm a ha)
      (fun r h1 h2 h3 => by rw [hvreg r h1 h2]; exact hreg r h1 h2 h3) hvs hvrip hres
    refine ⟨5 + 4, by omega, Or.inr ?_⟩
    rw [runP_add, hv, hy]; exact ⟨hRy, hcy, hov⟩
  · rw [h12, if_neg hres] at hvrip
    have cv : CodeAt C p v.rip ([.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx] ++
        gen C (u.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++
          [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx]))) c) := by
      rw [hvrip]; exact codeAt_right hc
    simp only [List.cons_append, List.nil_append] at cv
    have e11 := stepP_lea_dec hvs cv
    set v1 := stepP p v with hv1
    have hv1s : v1.stopped = false := by rw [e11]; exact hvs
    have cv1 := codeAt_next (s' := v1) (by rw [e11]) cv
    have e12 := stepP_st hv1s cv1
    set v2 := stepP p v1 with hv2
    have hv2s : v2.stopped = false := by rw [e12]; exact hv1s
    have cv2 := codeAt_next (s' := v2) (by rw [e12]) cv1
    have v12 : v.regs.get .r12 = s.regs.get .r12 := by rw [hvreg .r12 (by decide) (by decide), h12]
    have v1_12 : v1.regs.get .r12 = s.regs.get .r12 - slot 1 := by rw [e11]; simp [v12]
    have v1rdx : v1.regs.get .rdx = x := by
      rw [e11]; simp only [Regs.get_set_ne _ _ _ _ (show GPR.r12 ≠ GPR.rdx by decide)]
      rw [hvreg .rdx (by decide) (by decide), hrdx]
    refine ⟨5 + 2, by omega, Or.inl ⟨by omega, ?_⟩⟩
    rw [runP_add, hv, show runP p 2 v = v2 from rfl]
    refine r3_of_prepend (ws := [x]) hL hR0 (by simp; omega) (by rw [e12]; simpa using v1_12) ?_ ?_ ?_ hv2s ?_
    · intro j hj; simp only [List.length_singleton] at hj
      have : j = 0 := by omega
      subst this
      rw [e12]; simp only [List.length_singleton, List.getElem_cons_zero]
      rw [← v1_12, show slot 0 = (0 : W) from rfl]
      rw [v1rdx]; exact rd_write_same _ _ _
    · intro a ha hb'
      simp only [List.length_singleton] at hb'
      have hap0 : VIRBridge.Apart (s.regs.get .r12 - slot 1) a := by
        have := hb' 0 (by omega); simpa [slot] using this
      rw [e12, show v1.mem = v.mem by rw [e11], v1_12, show ∀ x : W, x + 0 = x from fun x => by simp,
        rd_write_apart _ _ _ _ hap0, hvm]
      exact hm a ha
    · intro r h1 h2 h3 h4
      rw [e12, e11]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
      rw [hvreg r h1 h2]; exact hreg r h1 h2 h3
    · have hq : v2.rip = u.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++
          [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx])) := by
        rw [e12, e11, hvrip]
        simp only [nxt, st, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
      have cv2' := cv2; rw [hq] at cv2'; rw [hq]; exact cv2'

-- SimMop.lean:594, 74 lines, 12 changed
theorem sim_mop_n {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {tbl : Table} {q : VIRL2.MOp} {os : List WOpd}
    {c : WCode} {ρ : List W} {k : List (WCode × List W)} {wm : WMem} {s : Cpu} (hR : R3 C p L (.run (.mop q os c) ρ k, wm) s)
    (hq : OpSimN C p q (mcost q)) (hneed : need (catOf os) ≤ L.bufN) (hcan : MopCanon q os ρ) {W' : WSt × WMem}
    (hstep : stepW tbl (.run (.mop q os c) ρ k, wm) = some W') :
    ∃ n, 0 < n ∧ ((n ≤ ecost (catOf os) + mcost q + 7 ∧ R3 C p L W' (runP p n s)) ∨ (ResExit L (runP p n s) ∧ Common L wm (runP p n s) ∧ EnvOver L ρ k 1)) := by
  have hR0 := hR
  obtain ⟨hs, hcode, hcom, hlo, hhi, hw, hfr, hsl, hocc⟩ := hR
  have hB : s.regs.get .r14 = L.buf := hcom.1
  have hL := E.ok
  set tl : List AI := [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx] with htl
  set pre : List AI := mopPre C q os with hpre_def
  have hc0 : CodeAt C p s.rip (pre ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c) := by
    have h0 := hcode; simp only [gen] at h0; exact h0
  have hc : CodeAt C p s.rip (evalTo C 0 (catOf os) ++ (mopCode C q ++ (envRoom C 1 ++ (tl ++
      gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c)))) := by
    have := hc0
    rw [show pre ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c =
      evalTo C 0 (catOf os) ++ (mopCode C q ++ (envRoom C 1 ++ (tl ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c))) by
        simp only [hpre_def, mopPre, evalArgs, htl, List.append_assoc]] at this
    exact this
  have hpre : EvalPre s 0 L.bufN ρ := ⟨hw, by rw [hB]; exact hL.buf_nowrap,
    fun i j _ hi hj => by rw [hB]; exact buf_env_apart hL hi hlo hhi hj⟩
  have hpost := evalTo_run_t (C := C) (p := p) (canon_of_codeAt E E.ovf) (catOf os) 0 s _ ρ L.bufN hs hc (by omega) hpre
  simp only [EvalPost_t] at hpost
  simp only [stepW, evalWL_catOf] at hstep
  cases hi : evalW ρ (catOf os) with
  | bad => rw [hi] at hstep; simp at hstep
  | ovf =>
    rw [hi] at hpost hstep
    simp only [Option.some.injEq] at hstep
    subst hstep
    obtain ⟨n1, u1, hr1, hl1, hs1, hrip1, hf1⟩ := hpost
    obtain ⟨v, hv, hRv⟩ := ovf_exit E hR0 (agree_of_frame hB hf1) hf1.2 hs1 hrip1
    exact ⟨n1 + 4, by omega, inlT (by omega) (by rw [runP_add, hr1, hv]; exact hRv)⟩
  | ok xs =>
    rw [hi] at hpost hstep
    dsimp only at hstep
    obtain ⟨n1, u1, hr1, hl1, hs1, hrip1, hw1, hf1⟩ := hpost
    cases hd : decWL q.args xs with
    | none => rw [hd] at hstep; simp at hstep
    | some cs =>
      rw [hd] at hstep
      dsimp only at hstep
      have ag1 : AgreeBuf L s.mem u1.mem := agree_of_frame hB hf1
      have hB1 : u1.regs.get .r14 = L.buf := by rw [hf1.2 .r14 (by decide) (by decide) (by decide), hB]
      have c1 : CodeAt C p u1.rip (mopCode C q ++ (envRoom C 1 ++ (tl ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c))) := by
        rw [hrip1]; exact codeAt_right hc
      have hxs : ∀ j (h : j < xs.length), rd u1.mem (u1.regs.get .r14 + slot j) = xs[j] := by
        intro j hj; rw [hB1, ← hB]; have := (wordsAt_slot.mp hw1) j hj; simpa using this
      obtain ⟨n2, u2, hr2, hl2, hs2, hm2, hreg2, hres⟩ :=
        hq xs cs u1 _ hd (hcan xs cs ((evalWL_catOf ρ os).trans hi) hd) hs1 c1 hxs
      have ag2 : AgreeBuf L s.mem u2.mem := by rw [hm2]; exact ag1
      have reg2 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → u2.regs.get r = s.regs.get r :=
        fun r a b d => by rw [hreg2 r a b d]; exact hf1.2 r a b d
      cases ha : q.apply cs with
      | none =>
        rw [ha] at hstep hres
        simp only [Option.some.injEq] at hstep
        subst hstep
        obtain ⟨v, hv, hRv⟩ := fault_exit E hR0 ag2 reg2 hs2 hres
        exact ⟨n1 + n2 + 4, by omega, inlT (by omega) (by rw [runP_add, runP_add, hr1, hr2, hv]; exact hRv)⟩
      | some r =>
        rw [ha] at hstep hres
        simp only [Option.some.injEq] at hstep
        subst hstep
        obtain ⟨hrip2, hrdx2⟩ := hres
        have haddr : s.rip + BitVec.ofNat 64 (bytes C pre) = u2.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++ tl)) := by
          rw [hrip2, hrip1, hpre_def]
          simp only [mopPre, evalArgs, htl, bytes_append, ofNat_add64, BitVec.add_assoc]
        have c2 : CodeAt C p u2.rip (envRoom C 1 ++ (tl ++ gen C (u2.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++ tl))) c)) := by
          rw [← haddr, hrip2]; exact codeAt_right c1
        obtain ⟨n3, hn3, h3⟩ := push_tail_n E hR0 ag2 reg2 hs2 hrdx2 c2
        refine ⟨n1 + n2 + n3, by omega, ?_⟩
        rw [runP_add, runP_add, hr1, hr2]; exact h3.imp_left fun h => ⟨by omega, h.2⟩

/-! ## The price of a word step -/

/-- The machine steps of one word step, at most. -/
def cost (nt : Nat) : WCode → Nat
  | .mop q os _ => ecost (catOf os) + mcost q + 7
  | c => scost nt c

/-! ## No code of a run wraps round the address space -/

/-- The current code and every pending one have at most N bytes. -/
def Fits (C : Ctx3) (N : Nat) : WSt → Prop
  | .run c _ k => gsz C c ≤ N ∧ ∀ e ∈ k, gsz C e.1 ≤ N
  | _ => True

theorem fits_step {C : Ctx3} {tbl : Table} {N : Nat} (hT : ∀ e ∈ tbl, gsz C e.2 ≤ N) {W W' : WSt × WMem} (h : Fits C N W.1)
    (hs : stepW tbl W = some W') : Fits C N W'.1 := by
  obtain ⟨w, m⟩ := W
  cases w with
  | done _ => simp [stepW] at hs
  | fault => simp [stepW] at hs
  | ovf => simp [stepW] at hs
  | run c ρ k =>
    obtain ⟨hc, hk⟩ := h
    cases c with
    | ret o =>
      simp only [stepW] at hs
      split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs
      · trivial
      · exact ⟨hk _ (List.mem_cons_self ..), fun e he => hk e (List.mem_cons_of_mem _ he)⟩
      · trivial
    | letE c₁ c₂ =>
      simp only [stepW, Option.some.injEq] at hs; subst hs
      simp only [gsz] at hc
      exact ⟨by omega, fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; simp only; omega) (hk e)⟩
    | load off idx c =>
      simp only [gsz] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;> first | trivial | exact ⟨by omega, hk⟩
    | store off idx v c =>
      simp only [gsz] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;> first | trivial | exact ⟨by omega, hk⟩
    | app f x =>
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first | trivial | (rename_i h; exact ⟨hT _ (List.mem_of_getElem? h), hk⟩)
    | ite o c₁ c₂ =>
      simp only [gsz] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;> first | trivial | exact ⟨by omega, hk⟩
    | case o n₁ n₂ c₁ c₂ =>
      simp only [gsz] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;> first | trivial | exact ⟨by omega, hk⟩
    | mop q os c =>
      simp only [gsz] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;> first | trivial | exact ⟨by omega, hk⟩

theorem fits_run {C : Ctx3} {tbl : Table} {N : Nat} (hT : ∀ e ∈ tbl, gsz C e.2 ≤ N) {k : Nat} {W W₁ : WSt × WMem} (h : WN tbl k W W₁) :
    Fits C N W.1 → Fits C N W₁.1 := by
  induction h with
  | refl => exact id
  | step hs _ ih => exact fun hn => ih (fits_step hT hn hs)

theorem le_sum_of_mem : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | _ :: l, a, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum_of_mem h; omega

/-- The premise on the whole program bounds each part. -/
theorem fits_all {C : Ctx3} {tbl : Table} {main : WCode} {N : Nat} (hb : bytes C (allCode C tbl main) ≤ N) :
    gsz C main ≤ N ∧ ∀ e ∈ tbl, gsz C e.2 ≤ N := by
  simp only [allCode, bytes_append, bytes_flatMap, bytes_gen] at hb
  refine ⟨by omega, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hm : (tbl[i], i) ∈ tbl.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have := le_sum_of_mem (List.mem_map_of_mem (f := fun q : (Bool × WCode) × Nat => gsz C q.1.2) hm)
  simp only at this
  omega

/-! ## One word step, any code form -/

/-- **sim_step_n.** `S3.sim_step`, with at most `cost` machine steps when the successor is reached as an R3 state. -/
theorem sim_step_n {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) (hC : ∀ o, 1 ≤ C.ilen o) {tbl : Table} (hT : TblOk C p tbl)
    {c : WCode} {ρ : List W} {k : List (WCode × List W)} {wm : WMem} {W' : WSt × WMem} {s : Cpu}
    (hR : R3 C p L (.run c ρ k, wm) s) (hok : StepOk L (.run c ρ k)) (hfit : gsz C c < 2 ^ 64)
    (hstep : stepW tbl (.run c ρ k, wm) = some W') (hnf : C.chk = false → W'.1 ≠ .fault) :
    ∃ n, 0 < n ∧ ((n ≤ cost tbl.length c ∧ R3 C p L W' (runP p n s)) ∨
      (ResExit L (runP p n s) ∧ Common L W'.2 (runP p n s) ∧ ResWhy L (.run c ρ k))) := by
  by_cases hc : ∃ q os c', c = .mop q os c'
  · obtain ⟨q, os, c', rfl⟩ := hc
    simp only [StepOk] at hok
    have hn : need (catOf os) ≤ L.bufN := by have h1 := hok.1; simp [needMop, s3ok_all] at h1; omega
    have hb : bytes C (mopCode C q) < 2 ^ 64 := by simp only [gsz, mopPre, bytes_append] at hfit; omega
    obtain ⟨n, hn', h | ⟨h1, h2, h3⟩⟩ :=
      sim_mop_n E hR (opSimN_of hC (canon_of_codeAt E E.fault) E.fault q hb) hn hok.2 hstep
    · exact ⟨n, hn', Or.inl h⟩
    · exact ⟨n, hn', Or.inr ⟨h1, by rw [stepW_mop_mem hstep]; exact h2, Or.inl h3⟩⟩
  · have ht : timed c = true := by cases c <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hc
    have he : cost tbl.length c = scost tbl.length c := by cases c <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hc
    rw [he]; exact sim_step_t E hT ht hR hok hstep hnf

/-! ## Word runs -/

/-- A word run from W to W₁ whose steps cost t together. -/
inductive WC (tbl : Table) : Nat → WSt × WMem → WSt × WMem → Prop
  | refl (W : WSt × WMem) : WC tbl 0 W W
  | step {t : Nat} {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem} {W' W₁ : WSt × WMem} :
      stepW tbl (.run c ρ k, m) = some W' → WC tbl t W' W₁ → WC tbl (cost tbl.length c + t) (.run c ρ k, m) W₁

/-- Every word run from W costs at most B. -/
def Cheap (tbl : Table) (B : Nat) (W : WSt × WMem) : Prop := ∀ n W₁, WN tbl n W W₁ → ∃ t, t ≤ B ∧ WC tbl t W W₁

/-- **s3_run_n.** A word run of price t, from an R3 state, with `StepOk` and `Fits` at every state it reaches: the machine reaches R3 at the run's
    end in at most t steps, or some reached word state has a reason for RES. -/
theorem s3_run_n {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) (hC : ∀ o, 1 ≤ C.ilen o) {tbl : Table} (hT : TblOk C p tbl)
    {N : Nat} (hN : N < 2 ^ 64) {t : Nat} {W Wf : WSt × WMem}
    (hrun : WC tbl t W Wf) : ∀ s, R3 C p L W s → (∀ k W₁, WN tbl k W W₁ → StepOk L W₁.1) → (∀ k W₁, WN tbl k W W₁ → Fits C N W₁.1) →
      (C.chk = false → ∀ k W₁, WN tbl k W W₁ → W₁.1 ≠ .fault) →
      (∃ m, m ≤ t ∧ R3 C p L Wf (runP p m s)) ∨ ∃ k Wr, WN tbl k W Wr ∧ ResWhy L Wr.1 := by
  induction hrun with
  | refl W => intro s hR _ _ _; exact Or.inl ⟨0, le_refl _, hR⟩
  | step hst _ ih =>
    intro s hR hok hfit hnf
    obtain ⟨n₁, -, ⟨hb, h⟩ | ⟨-, -, h3⟩⟩ :=
      sim_step_n E hC hT hR (hok 0 _ (.refl _)) (lt_of_le_of_lt (hfit 0 _ (.refl _)).1 hN) hst
        (fun hc => hnf hc 1 _ (.step hst (.refl _)))
    · rcases ih _ h (fun k W₁ hk => hok (k + 1) W₁ (.step hst hk)) (fun k W₁ hk => hfit (k + 1) W₁ (.step hst hk))
        (fun hc k W₁ hk => hnf hc (k + 1) W₁ (.step hst hk)) with ⟨m, hm, hR'⟩ | ⟨k, Wr, hk, hy⟩
      · exact Or.inl ⟨n₁ + m, by omega, by rw [runP_add]; exact hR'⟩
      · exact Or.inr ⟨k + 1, Wr, .step hst hk, hy⟩
    · exact Or.inr ⟨0, _, .refl _, h3⟩

/-- **s3_refines_n.** `S3.B.lift3u` for a word run of price t: at most t + 3 machine steps from the entry stub. -/
theorem s3_refines_n {ilen : X86.Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    {lay : Int → W} {τfin : VIRL2.Ty₂} {I₀ : St × VIRL2.Store}
    (hCdef : C = ctxOfU ilen tbl main base) (hp : p = lower3u ilen tbl main base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hT64 : tbl.length < 2 ^ 64)
    (hNm : needW main ≤ L.bufN) (hNt : ∀ e ∈ tbl, needW e.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {ρ₀ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hrip : s.rip = base)
    (h0 : VIRC.B.SRel tbl lay τfin I₀ (.run main ρ₀ [], wm)) (hlive : ∀ a, VIRBridge.Live I₀.2 lay a → L.live a)
    (hnf : ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → W₁.1 ≠ .fault)
    {t : Nat} {Wf : WSt × WMem} (hrun : WC tbl t (.run main ρ₀ [], wm) Wf) :
    (∃ m, m ≤ t + 3 ∧ R3 C p L Wf (runP p m s)) ∨ ∃ k Wr, WN tbl k (.run main ρ₀ [], wm) Wr ∧ ResWhy L Wr.1 := by
  obtain ⟨hst, hF, hO, hR, hM, hTb⟩ := lower3_placed (bc := false) hCdef hp hC hb
  have E : StepEnv C p L := ⟨hL, hcanon, hretc, hF, hO, hR⟩
  have hC' : ∀ o, 1 ≤ C.ilen o := by subst hCdef; exact hC
  have hT : TblOk C p tbl := ⟨by subst hCdef; rfl, by subst hCdef; exact hT64, hTb⟩
  have hE : Entry C p L main ρ₀ wm s := ⟨hD.stopped, by rw [hrip]; exact hst, by rw [hrip]; exact hstub, hM, hD.r14, hD.rbx,
    hD.r12, hD.rsp, hD.ret, hD.cb16, hD.cb24, hD.rep, hD.words, hD.hi, hD.stk⟩
  obtain ⟨f1, f2⟩ := fits_all (N := bytes C (allCode C tbl main)) (le_refl _)
  have hsem : ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → StepSem L W₁.1 := by
    intro k W₁ hk
    rcases S3.B.srel_reach_R hT64 hk h0 with ⟨I₁, h1, h2⟩ | ht
    · exact S3.B.stepSem_of_srel hT64 h1 (fun a ha => hlive a (live_of_R h2 a ha))
    · obtain ⟨w, m⟩ := W₁
      rcases ht with ht | ht <;> (simp only at ht; subst ht; trivial)
  rcases s3_run_n E hC' hT hb hrun (runP p 3 s) (entry_r3 E hE)
      (fun k W₁ hk => stepOk_of (needOk_run hNt hk ⟨hNm, by simp⟩) (hsem k W₁ hk))
      (fun k W₁ hk => fits_run f2 hk ⟨f1, by simp⟩) (fun _ => hnf) with ⟨m, hm, h⟩ | h
  · exact Or.inl ⟨3 + m, by omega, by rw [runP_add]; exact h⟩
  · exact Or.inr h

end Brownfield.NS

#print axioms Brownfield.NS.sim_step_n
#print axioms Brownfield.NS.s3_refines_n
