/-
  O95, STATUS-vir 978 (s4/PREDICTIONS-S4-DEFLATE-ROOM.md, steps 4 to 7): the compiled DEFLATE never runs out of room. `deflate_x86_NS`
  ends in an alternative, RES; here it is gone, for ENV room of 41 words and STACK room for 10 frames.
    main_shape, table_shape   the compiled step: one test of the mode, one call in the branch for mode TABLE, four functions
    others_noCall             the code of every other mode makes no call into the table
    bit_runs                  the 2,048 closed runs of that one call, checked by the kernel in eight parts
    step_safe                 no state of one step's word run needs more
    deflate_x86_room          for every k the machine is at the loop head for the k-th time
  `drv_iter_W` is the text of `K7.drv_iter_DS` (DriverKS.lean) by counted replacement: its premise on the table becomes a premise on the
  word run. Nothing proved is edited.
-/
import K7.DriverKS
import K7.RoomRun

namespace K7

section
open VIRC VIRL1 VIRL2 X86 S3 K5

set_option maxHeartbeats 1000000 in
open VIRL1 VIRL2 in
/-- **drv_iter_W.** `drv_iter_DS` for a step whose table may not be empty: RES is closed by the premise that no state which the word run
    reaches has a reason for it. At least one machine step is taken. Names no program. -/
theorem drv_iter_W (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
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
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {s : Cpu} (hA : AtHead L H ρw m s)
    (hnr : ∀ j Wr, WN (lower2T [tcap] e []).2 j (.run (lower2T [tcap] e []).1 ρw [], m) Wr → ¬ ResWhy L Wr.1) :
    ∃ n ρw' m', 1 ≤ n ∧ AtHead L H ρw' m' (runP P n s) ∧
        EnvRel (lower2T [tcap] e []).2 lay σ₁ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw' ∧
        Layout σ₁ lay ∧ MemRel lay σ₁ m' ∧ σ₁.R = σ.R := by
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
    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, hj, -, hwhy, -, -⟩⟩ :=
      s3_refines_from_s2S (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN
    · obtain ⟨hRet, hcm, -, hbuf⟩ := hR3
      cases hv with
      | cap hRp =>
        obtain ⟨w, hw', hAt⟩ := after_done hL hRet hcm hbuf (by rw [hRet.2.1]; exact hcT) hX hH hN hE hA.stk
        exact ⟨1 + mm + 10, _, m₁, by omega, by rw [runP_add, r1, hw']; exact hAt, he₁, hl₁, hm₁, hR₁⟩
    · exact absurd hwhy (hnr j Wr hj)
  · exact absurd hov (compile_noovf [tcap] [true] e tcap [.const (.cap p)] ρw hty hw hf hok rfl (good_cap1 p) hT he hl hm hsrc
      k W' hWN)

end

section
open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5

/-- Close `a = b` by the kernel alone. -/
elab "by_kernel" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

/-! ## The shape of the compiled step -/

/-- The two arms of the first test, when the code is a load and a test. -/
def armsOf : WCode → WCode × WCode
  | .load _ _ (.ite _ a b) => (a, b)
  | c => (c, c)
/-- The code after the call, when the code is two loads and a `let`. -/
def afterCall : WCode → WCode
  | .load _ _ (.load _ _ (.letE _ b)) => b
  | c => c

/-- The code of every mode but TABLE. -/
def others : WCode := (armsOf (lower2T [tcap] stepT []).1).2
/-- Mode TABLE's code after its call. -/
def tabRest : WCode := afterCall (armsOf (lower2T [tcap] stepT []).1).1

/-- The bit of a byte: strip, power, compare. -/
def bitB : WCode :=
  .letE (.app (.imm [1]) (.cat (.cat (.arith .sub (.imm [7]) (.drop 1 (.slice 0 2))) (.drop 1 (.slice 0 2))) (.take 1 (.slice 0 2)))) <|
  .letE (.app (.imm [3]) (.drop 1 (.slice 1 2))) <|
  .ite (.arith .lt (.slice 1 1) (.slice 0 1)) (.ret (.imm [0])) (.ret (.imm [1]))
/-- Strip the bits above the one asked for. -/
def stripB : WCode :=
  .ite (.arith .le (.take 1 (.take 2 (.slice 0 3))) (.imm [0])) (.ret (.drop 2 (.slice 0 3))) <|
  .letE (.app (.imm [2]) (.arith .add (.drop 1 (.take 2 (.slice 0 3))) (.take 1 (.take 2 (.slice 0 3))))) <|
  .letE (.ite (.arith .lt (.drop 2 (.slice 1 3)) (.slice 0 1)) (.ret (.drop 2 (.slice 1 3)))
    (.ret (.arith .sub (.drop 2 (.slice 1 3)) (.slice 0 1)))) <|
  .app (.slice 5 1) (.cat (.cat (.arith .sub (.take 1 (.take 2 (.slice 2 3))) (.imm [1])) (.drop 1 (.take 2 (.slice 2 3)))) (.slice 0 1))
/-- A power of two, by recursion. -/
def powB : WCode :=
  .ite (.arith .le (.slice 0 1) (.imm [0])) (.ret (.imm [1])) <|
  .letE (.app (.slice 1 1) (.arith .sub (.slice 0 1) (.imm [1]))) (.ret (.arith .mul (.imm [2]) (.slice 0 1)))

/-- The table of the compiled step, written out. -/
def stepTbl : Table := [(true, bitB), (true, stripB), (true, powB), (true, powB)]

theorem table_shape : (lower2T [tcap] stepT []).2 = stepTbl := by by_kernel

theorem main_shape : (lower2T [tcap] stepT []).1 =
    .load 0 (.imm [0]) (.ite (.arith .eq (.slice 0 1) (.imm [0]))
      (.load 1 (.imm [18]) (.load 2 (.imm [19]) (.letE (.app (.imm [0]) (.cat (.slice 1 1) (.slice 0 1))) tabRest))) others) := by
  by_kernel

theorem others_noCall : noCall others = true ∧ S3.envM others 3 ≤ 41 ∧ S3.frD others ≤ 10 :=
  ⟨by by_kernel, by decide +kernel⟩
theorem tabRest_noCall : noCall tabRest = true ∧ S3.envM tabRest 6 ≤ 41 ∧ S3.frD tabRest ≤ 10 :=
  ⟨by by_kernel, by decide +kernel⟩

/-! ## The one call -/

/-- The run of the call for byte tb and bit ti answers with one word, within 25 words and 9 frames. -/
def bitOk (tb ti : Nat) : Bool :=
  match runC stepTbl 25 9 200 bitB [BitVec.ofNat 64 tb, BitVec.ofNat 64 ti, 0] [] with
  | some [_] => true
  | _ => false

/-- The 256 runs for bit ti. -/
def bitsOk (ti : Nat) : Bool := (List.range 256).all fun tb => bitOk tb ti

-- One statement for all 2,048 is checked too, but in 22 GB of memory. In eight parts it is 7 GB.
theorem bits0 : bitsOk 0 = true := by by_kernel
theorem bits1 : bitsOk 1 = true := by by_kernel
theorem bits2 : bitsOk 2 = true := by by_kernel
theorem bits3 : bitsOk 3 = true := by by_kernel
theorem bits4 : bitsOk 4 = true := by by_kernel
theorem bits5 : bitsOk 5 = true := by by_kernel
theorem bits6 : bitsOk 6 = true := by by_kernel
theorem bits7 : bitsOk 7 = true := by by_kernel

/-- **bit_runs.** All 2,048 of them. -/
theorem bit_runs : ∀ ti : Nat, ti < 8 → bitsOk ti = true
  | 0, _ => bits0
  | 1, _ => bits1
  | 2, _ => bits2
  | 3, _ => bits3
  | 4, _ => bits4
  | 5, _ => bits5
  | 6, _ => bits6
  | 7, _ => bits7
  | _ + 8, h => absurd h (by omega)

theorem bit_run {tb ti : Nat} (h1 : tb < 256) (h2 : ti < 8) :
    ∃ w, runC stepTbl 25 9 200 bitB [BitVec.ofNat 64 tb, BitVec.ofNat 64 ti, 0] [] = some [w] := by
  have h := List.all_eq_true.mp (bit_runs ti h2) tb (List.mem_range.mpr h1)
  unfold bitOk at h
  split at h
  · rename_i w hw; exact ⟨w, hw⟩
  · simp at h

/-! ## One step -/

/-- The word run of one step is safe, if in mode 0 the two counters are in range. -/
theorem step_safe_words {a len : W} {m : WMem} (h : m (cellAddr a 0) = 0 → ∃ tb ti : Nat, tb < 256 ∧ ti < 8 ∧
    m (cellAddr a 18) = BitVec.ofNat 64 tb ∧ m (cellAddr a 19) = BitVec.ofNat 64 ti) :
    Safe (lower2T [tcap] stepT []).2 41 10 (.run (lower2T [tcap] stepT []).1 [a, len] [], m) := by
  rw [main_shape, table_shape]
  refine safe_load rfl rfl rfl (by simp [S3.kSize]) ?_
  refine safe_ite (b := decide (m (cellAddr a 0) = 0)) rfl (by simp [S3.kSize]) (fun h0 => ?_) (fun _ => ?_)
  · obtain ⟨tb, ti, h1, h2, e1, e2⟩ := h (of_decide_eq_true h0)
    refine safe_load rfl rfl rfl (by simp [S3.kSize]) ?_
    refine safe_load rfl rfl rfl (by simp [S3.kSize]) ?_
    rw [e1, e2]
    refine safe_letE (by simp [S3.kSize]) ?_
    refine safe_app (b := bitB) rfl rfl rfl (by simp [S3.kSize, S3.wid]) ?_
    obtain ⟨w, hw⟩ := bit_run h1 h2
    refine safe_run (K := []) (by simp [S3.kSize]) (by simp) 200 bitB _ [] [w] hw m ?_
    obtain ⟨g1, g2, g3⟩ := tabRest_noCall
    exact safe_static g1 (by simp) g2 g3
  · obtain ⟨g1, g2, g3⟩ := others_noCall
    exact safe_static g1 (by simp) g2 g3

/-- **step_safe.** From a store with DEFLATE's invariant, no state of one step's word run holds more than 41 words or 10 frames. -/
theorem step_safe {b : Array Nat} {om : Nat} {lit : Bool} {p : Int} {σ : Store} {L : Nat} {f : Int → Int} {m : WMem}
    (hw : World σ p L f) (hL : 20 ≤ L) (hI : InvG b om lit f) (hm : MemRel scaleLay σ m) :
    Safe (lower2T [tcap] stepT []).2 41 10 (.run (lower2T [tcap] stepT []).1 (capWords scaleLay p L) [], m) := by
  have hc : ∀ i : Nat, i < L → m (cellAddr (scaleLay p) (BitVec.ofNat 64 i)) = BitVec.ofInt 64 (f i) := fun i hi =>
    hm p L hw.reg i hi _ (hw.cell i (by omega) (by omega))
  refine step_safe_words (fun h0 => ?_)
  have e0 : BitVec.ofInt 64 (f 0) = 0 := (hc 0 (by omega)).symm.trans h0
  have hmode : f cMODE = mTABLE := by
    have hv := hI.mode_ok
    show f 0 = 0
    change f 0 ∈ validModes at hv
    revert e0 hv
    generalize f 0 = z
    intro e0 hv
    simp only [validModes, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> first | rfl | exact absurd e0 (by decide)
  obtain ⟨t1, t2, t3, t4⟩ := hI.tb_rng hmode
  refine ⟨(f cTB).toNat, (f cTI).toNat, by omega, by omega, ?_, ?_⟩
  · refine (hc 18 (by omega)).trans ?_
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg t1]; rfl
  · refine (hc 19 (by omega)).trans ?_
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg t3]; rfl

/-! ## The driver -/

set_option maxHeartbeats 1000000 in
open S3 X86 in
/-- **deflate_x86_room.** `deflate_x86_NS` without its RES alternative: with ENV room for 41 words and STACK room for 10 frames, for every k
    with `iterS p k (initStore …) = some σ` there is a step n ≥ k at which the machine is at the loop head with its memory related to σ. -/
theorem deflate_x86_room {b : Array Nat} {om : Nat} {lit : Bool} {p : Int} (hbyte : ∀ x ∈ b, x < 256)
    (hn32 : b.size < 2 ^ 32) (hom32 : om < 2 ^ 32) (hp0 : 0 ≤ p) (hp1 : p + L0 b.size om ≤ 2 ^ 60)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {P : Program} {L : Lay3} {H X : W}
    (hCdef : C = ctxOf ilen (lower2T [tcap] stepT []).2 (lower2T [tcap] stepT []).1 base)
    (hsub : ∀ a i, (lower3 ilen (lower2T [tcap] stepT []).2 (lower2T [tcap] stepT []).1 base).at? a = some i → P.at? a = some i) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T [tcap] stepT []).2 (lower2T [tcap] stepT []).1) < 2 ^ 64)
    (hNm : needW (lower2T [tcap] stepT []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [tcap] stepT []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    (hcode : CodeAt C P H (loopCode base L.env0 X H)) (hbase : canonical base = true) (hX : canonical X = true)
    (hH : canonical H = true) (hret : L.ret0 = H + 5) (hN : 2 ≤ L.bufN) (hE : L.env0.toNat + 8 * 2 ≤ L.envTop.toNat)
    (hlv : ∀ a, VIRBridge.Live (initStore b om lit p) scaleLay a → L.live a)
    {s : Cpu} (hA : AtHead L H (capWords scaleLay p (L0 b.size om)) (scaleMem (initStore b om lit p)) s)
    (hEnv : 8 * 41 ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (10 + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∀ (k : Nat) (σ : Store), iterS p k (initStore b om lit p) = some σ →
      ∃ n ρw' m', k ≤ n ∧ AtHead L H ρw' m' (runP P n s) ∧
          EnvRel (lower2T [tcap] stepT []).2 scaleLay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw' ∧
          Layout σ scaleLay ∧ MemRel scaleLay σ m' ∧ σ.R = (initStore b om lit p).R := by
  have h0 := deflate_noovf_loaded (lit := lit) hbyte hn32 hom32 hp0 hp1 0 (initStore b om lit p) rfl
  have hreg : (initStore b om lit p).R.lookup p = some (L0 b.size om) := by
    rw [(reach_shape (lit := lit) (p := p) hbyte hn32 hom32 0 (initStore b om lit p) rfl).reg]; exact Finmap.lookup_singleton_eq
  intro k
  induction k with
  | zero =>
    intro σ h
    simp only [iterS, Option.some.injEq] at h
    subst h
    exact ⟨0, _, _, le_refl _, hA, envRel_cap hreg, h0.1, h0.2.1, rfl⟩
  | succ k ih =>
    intro σ h
    rw [iterS_succ'] at h
    cases h1 : iterS p k (initStore b om lit p) with
    | none => rw [h1] at h; cases h
    | some σk =>
      rw [h1, Option.bind_some] at h
      obtain ⟨n₁, ρw', m', hn₁, hA', he', hl', hm', hR'⟩ := ih σk h1
      · have hs := stepS_steps_p h
        rw [← stepT_inst] at hs
        have hsrc : SrcInRange (instL 0 [(Atom.const (.cap p) : Atom₂)] stepT, σk) := by
          rw [stepT_inst]; exact deflate_inrange hbyte hn32 hom32 k σk h1
        have hnr : ∀ j Wr, WN (lower2T [tcap] stepT []).2 j (.run (lower2T [tcap] stepT []).1 ρw' [], m') Wr → ¬ ResWhy L Wr.1 := by
          obtain ⟨f, hw, hI, -⟩ := reach_inv (om := om) (lit := lit) hbyte k _ σk
            ⟨_, initStore_world b om lit p, Inv_init b om lit, Mag_init b om lit⟩ h1
          obtain ⟨N, hN', rfl⟩ := envRel_cap_inv he'
          rw [hw.reg] at hN'; cases hN'
          exact fun j Wr hr => within_noRes (step_safe hw (by unfold L0; omega) hI.1 hm' j Wr hr) hEnv hStk
        obtain ⟨n₂, ρw'', m'', hn₂, hA'', he'', hl'', hm'', hR''⟩ :=
          drv_iter_W stepT stepT_typed stepT_wfB stepT_fnOk stepT_ok2 stepT_table hs hsrc he' hl' hm' hCdef hsub hC hb hNm hNt hL
            hcanon hretc hstub hcode hbase hX hH hret hN hE (fun a ha => hlv a (live_of_R hR' a ha)) hA' hnr
        exact ⟨n₁ + n₂, ρw'', m'', by omega, by rw [runP_add]; exact hA'', he'', hl'', hm'', hR''.trans hR'⟩

end

end K7

#print axioms K7.drv_iter_W
#print axioms K7.bit_runs
#print axioms K7.step_safe
#print axioms K7.deflate_x86_room
