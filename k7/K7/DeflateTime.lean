/-
  O95, STATUS-vir 982 (s4/PREDICTIONS-S4-DEFLATE-TIME.md, step 3): a running time for the compiled DEFLATE. `deflate_x86_room` says that the machine
  is at the loop head for the k-th time after some number of steps; here the number is at most 4,320 k.
    bit_costs          the 2,048 closed calls cost at most 3,975 machine steps each, checked by the kernel in eight parts
    step_cheap         one step's word run costs at most 4,306: mode TABLE with its call; every other mode costs at most 1,021
    drv_iter_T         one turn of the driver's loop: the call, the entry stub (3) and the loop's tail (10) make it 14 more
    deflate_x86_time   the k-th visit to the loop head is within 4,320 k steps
  `drv_iter_T`, `step_cheap` and `deflate_x86_time` are the texts of `drv_iter_W`, `step_safe` and `deflate_x86_room` (DeflateRoom.lean) by counted
  replacement. Nothing proved is edited.
-/
import K7.DeflateRoom
import K7.TimeRun

namespace K7

section
open VIRC VIRL1 VIRL2 X86 S3 K5

set_option maxHeartbeats 1000000 in
open VIRL1 VIRL2 in
/-- **drv_iter_T.** `drv_iter_W` with its machine steps: at most B + 14, if every word run of the step costs at most B. Names no program. -/
theorem drv_iter_T (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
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
    (hnr : ∀ j Wr, WN (lower2T [tcap] e []).2 j (.run (lower2T [tcap] e []).1 ρw [], m) Wr → ¬ ResWhy L Wr.1)
    {B : Nat} (hch : Cheap (lower2T [tcap] e []).2 B (.run (lower2T [tcap] e []).1 ρw [], m)) :
    ∃ n ρw' m', n ≤ B + 14 ∧ AtHead L H ρw' m' (runP P n s) ∧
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
    obtain ⟨t, ht, hWC⟩ := hch _ _ hWN
    rcases
      s3_refines_t (b := true) hCdef hsub hC hb hT hNm hNt hL hcanon hretc hstub hDC hrip1 h0 hlive
        (fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWC with ⟨mm, hmm, hR3⟩ | ⟨j, Wr, hj, hwhy⟩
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

/-! ## What one step costs -/

theorem others_cost : tcost 4 others = 988 := by decide +kernel
theorem tabRest_cost : tcost 4 tabRest = 227 := by decide +kernel

/-- The run of the call for byte tb and bit ti answers with one word, for at most 3,975 machine steps. -/
def bitCost (tb ti : Nat) : Bool :=
  match runB stepTbl 200 3975 bitB [BitVec.ofNat 64 tb, BitVec.ofNat 64 ti, 0] [] with
  | some [_] => true
  | _ => false

/-- The 256 runs for bit ti. -/
def bitsCost (ti : Nat) : Bool := (List.range 256).all fun tb => bitCost tb ti

theorem cost0 : bitsCost 0 = true := by by_kernel
theorem cost1 : bitsCost 1 = true := by by_kernel
theorem cost2 : bitsCost 2 = true := by by_kernel
theorem cost3 : bitsCost 3 = true := by by_kernel
theorem cost4 : bitsCost 4 = true := by by_kernel
theorem cost5 : bitsCost 5 = true := by by_kernel
theorem cost6 : bitsCost 6 = true := by by_kernel
theorem cost7 : bitsCost 7 = true := by by_kernel

/-- **bit_costs.** All 2,048 of them. -/
theorem bit_costs : ∀ ti : Nat, ti < 8 → bitsCost ti = true
  | 0, _ => cost0
  | 1, _ => cost1
  | 2, _ => cost2
  | 3, _ => cost3
  | 4, _ => cost4
  | 5, _ => cost5
  | 6, _ => cost6
  | 7, _ => cost7
  | _ + 8, h => absurd h (by omega)

theorem bit_cost {tb ti : Nat} (h1 : tb < 256) (h2 : ti < 8) :
    ∃ w, runB stepTbl 200 3975 bitB [BitVec.ofNat 64 tb, BitVec.ofNat 64 ti, 0] [] = some [w] := by
  have h := List.all_eq_true.mp (bit_costs ti h2) tb (List.mem_range.mpr h1)
  unfold bitCost at h
  split at h
  · rename_i w hw; exact ⟨w, hw⟩
  · simp at h

/-- Every word run of one step costs at most 4,306, if in mode 0 the two counters are in range. -/
theorem step_cheap_words {a len : W} {m : WMem} (h : m (cellAddr a 0) = 0 → ∃ tb ti : Nat, tb < 256 ∧ ti < 8 ∧
    m (cellAddr a 18) = BitVec.ofNat 64 tb ∧ m (cellAddr a 19) = BitVec.ofNat 64 ti) :
    Cheap (lower2T [tcap] stepT []).2 4306 (.run (lower2T [tcap] stepT []).1 [a, len] [], m) := by
  rw [main_shape, table_shape]
  refine cheap_mono (cheap_load (B := 4288) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
  refine cheap_mono (cheap_ite (B := 4273) (b := decide (m (cellAddr a 0) = 0)) rfl (fun h0 => ?_) (fun _ => ?_)) (Nat.le_of_eq (by by_kernel))
  · obtain ⟨tb, ti, h1, h2, e1, e2⟩ := h (of_decide_eq_true h0)
    refine cheap_mono (cheap_load (B := 4255) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
    refine cheap_mono (cheap_load (B := 4237) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
    rw [e1, e2]
    refine cheap_mono (cheap_letE (B := 4230) ?_) (Nat.le_of_eq (by by_kernel))
    refine cheap_mono (cheap_app (B := 4202) (b := bitB) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
    obtain ⟨w, hw⟩ := bit_cost h1 h2
    refine cheap_mono (cheap_run (B' := 227) (K := []) 200 3975 bitB _ [] [w] hw m ?_) (by decide)
    have hs := cheap_static (tbl := stepTbl) (c := tabRest) (ρ := [w] ++ [BitVec.ofNat 64 ti, BitVec.ofNat 64 tb, m (cellAddr a 0), a, len]) (k := []) (m := m)
      tabRest_noCall.1 (by simp)
    rw [show stepTbl.length = 4 from rfl, tabRest_cost] at hs
    exact hs
  · have hs := cheap_static (tbl := stepTbl) (c := others) (ρ := [m (cellAddr a 0), a, len]) (k := []) (m := m) others_noCall.1 (by simp)
    rw [show stepTbl.length = 4 from rfl, others_cost] at hs
    exact cheap_mono hs (by decide)

/-- **step_cheap.** From a store with DEFLATE's invariant, every word run of one step costs at most 4,306 machine steps. -/
theorem step_cheap {b : Array Nat} {om : Nat} {lit : Bool} {p : Int} {σ : Store} {L : Nat} {f : Int → Int} {m : WMem}
    (hw : World σ p L f) (hL : 20 ≤ L) (hI : InvG b om lit f) (hm : MemRel scaleLay σ m) :
    Cheap (lower2T [tcap] stepT []).2 4306 (.run (lower2T [tcap] stepT []).1 (capWords scaleLay p L) [], m) := by
  have hc : ∀ i : Nat, i < L → m (cellAddr (scaleLay p) (BitVec.ofNat 64 i)) = BitVec.ofInt 64 (f i) := fun i hi =>
    hm p L hw.reg i hi _ (hw.cell i (by omega) (by omega))
  refine step_cheap_words (fun h0 => ?_)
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
/-- **deflate_x86_time.** `deflate_x86_room` with the number of steps: for every k with `iterS p k (initStore …) = some σ` the machine is at the
    loop head, with its memory related to σ, after at most 4,320 k steps. -/
theorem deflate_x86_time {b : Array Nat} {om : Nat} {lit : Bool} {p : Int} (hbyte : ∀ x ∈ b, x < 256)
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
      ∃ n ρw' m', n ≤ k * 4320 ∧ AtHead L H ρw' m' (runP P n s) ∧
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
    exact ⟨0, _, _, Nat.zero_le _, hA, envRel_cap hreg, h0.1, h0.2.1, rfl⟩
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
        have hinv : (∀ j Wr, WN (lower2T [tcap] stepT []).2 j (.run (lower2T [tcap] stepT []).1 ρw' [], m') Wr → ¬ ResWhy L Wr.1) ∧
            Cheap (lower2T [tcap] stepT []).2 4306 (.run (lower2T [tcap] stepT []).1 ρw' [], m') := by
          obtain ⟨f, hw, hI, -⟩ := reach_inv (om := om) (lit := lit) hbyte k _ σk
            ⟨_, initStore_world b om lit p, Inv_init b om lit, Mag_init b om lit⟩ h1
          obtain ⟨N, hN', rfl⟩ := envRel_cap_inv he'
          rw [hw.reg] at hN'; cases hN'
          exact ⟨fun j Wr hr => within_noRes (step_safe hw (by unfold L0; omega) hI.1 hm' j Wr hr) hEnv hStk,
            step_cheap hw (by unfold L0; omega) hI.1 hm'⟩
        obtain ⟨n₂, ρw'', m'', hn₂, hA'', he'', hl'', hm'', hR''⟩ :=
          drv_iter_T stepT stepT_typed stepT_wfB stepT_fnOk stepT_ok2 stepT_table hs hsrc he' hl' hm' hCdef hsub hC hb hNm hNt hL
            hcanon hretc hstub hcode hbase hX hH hret hN hE (fun a ha => hlv a (live_of_R hR' a ha)) hA' hinv.1 hinv.2
        exact ⟨n₁ + n₂, ρw'', m'', by omega, by rw [runP_add]; exact hA'', he'', hl'', hm'', hR''.trans hR'⟩

end

end K7

#print axioms K7.drv_iter_T
#print axioms K7.bit_costs
#print axioms K7.step_cheap
#print axioms K7.deflate_x86_time
