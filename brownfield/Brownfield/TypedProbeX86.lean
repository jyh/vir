/-
  STATUS-vir row 517, stage B (PREDICTIONS-TYPED-PROBE-B): the T-lifted probe through the PROVED compiler. `u32_add_x86_proved` is
  `S3.compile_x86_proved` instantiated on stage A's `eU a` (TypedProbe.lean), held to the router's standard
  (k7/K7/RouterProved.lean):
  - every source and env premise is discharged, from stage A and from the empty store;
  - the target-side premises stay hypotheses.
  For every finishing source run, the answer is `bits 32` of a + 1 (C's `a + 1u`), and the machine reaches DONE with a result
  VRel-related to it, or OVF, or RES. The red came first: the same theorem with the answer a + 2 (attempts/TypedProbeX86Mut.lean,
  bf-053).
-/
import Brownfield.TypedProbe
import S3.Proved

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- Every field of `Layout` is vacuous on the empty store. -/
theorem layout_empty (lay : Int → W) : Layout Store.empty lay :=
  ⟨wf_empty, fun p n h => by simp [Store.empty] at h, fun p q n m h => by simp [Store.empty] at h,
    fun p n h => by simp [Store.empty] at h⟩

theorem memRel_empty (lay : Int → W) (m : WMem) : MemRel lay Store.empty m := fun p n h => by simp [Store.empty] at h

/-- The S2 code table of the lift has one entry (the dispatcher), whatever a is. -/
theorem eU_table (a : Int) : (lower2T [] (eU a) []).2.length = 1 := rfl

/-- **u32_add_x86_proved.** `uint32_t u32_add(uint32_t a) { return a + 1u; }`, lifted from clang -O0 IR by T and the agent, through
`S3.compile_x86_proved`. Its hypotheses are a's range, the run, and compile_x86_proved's target-side premises. -/
theorem u32_add_x86_proved (a : Int) (ha : inRange a = true) {lay : Int → W} {m : WMem}
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {P : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1 base)
    (hP : P = S3.lower3u ilen (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : S3.bytes C (S3.allCode C (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T [] (eU a) []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [] (eU a) []).2, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [] m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live Store.empty lay a → L.live a)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eU a, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofInt 32 a + 1 : BitVec 32)) ∧ ∃ mm,
      (∃ W', S3.R3 C P L W' (X86.runP P mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eU a) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eU a) []).2 j (.run (lower2T [] (eU a) []).1 [] [], m) Wr ∧
        S3.ResWhy L Wr.1 ∧ S3.ResExit L (X86.runP P mm s)) := by
  obtain ⟨h1, h2⟩ := eU_triple a Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [store_empty_union_right]; exact wf_empty)
  have hNF : S3.NoFaultP [] (eU a) Store.empty := by
    refine ⟨fun c hc => h1 c (by rw [store_empty_union_right]; exact hc), fun a' σ'' hs'' => ?_⟩
    obtain ⟨v, σq, hv, -⟩ := h2 a' σ'' (by rw [store_empty_union_right]; exact hs'')
    rw [hv]; rfl
  have hT : (lower2T [] (eU a) []).2.length < 2 ^ 64 := by rw [eU_table]; omega
  have hx := S3.compile_x86_proved [] [] (eU a) b32T [] [] (eU_typed a) (eU_wf a) (eU_fn a) (eU_ok2 a ha) rfl
    (fun _ h => by simp at h) hT .nil (layout_empty lay) (memRel_empty lay m) hCdef hP hC hb hNm hNt hL hcanon hretc
    hstub hD hrip hlive hNF
  obtain ⟨v, σq, hv, -, -, -, hq, -⟩ := h2 aR σ' (by rw [store_empty_union_right]; exact hs)
  have hwv : w = v := Option.some.inj (hev.symm.trans hv)
  exact ⟨hwv.trans hq, hx.1 aR σ' w hs hev⟩

end Brownfield

#print axioms Brownfield.layout_empty
#print axioms Brownfield.memRel_empty
#print axioms Brownfield.eU_table
#print axioms Brownfield.u32_add_x86_proved
