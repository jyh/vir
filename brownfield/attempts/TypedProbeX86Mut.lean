/- STATUS-vir row 517 stage B, RED FIRST (PREDICTIONS-TYPED-PROBE-B TB3). Not part of the library. This is TypedProbeX86.lean's theorem
   with the answer stated WRONG, as a + 2. Declared in this header BEFORE its build (bf-053): EXACTLY ONE error, at the answer's equation
   (the last `exact`), and everything else elaborates: the instantiation of `S3.compile_x86_proved`, its discharged source and env
   premises, and the table length. This is also the first build that resolves the s3 dependency, so TB1 is read from its log. -/
import Brownfield.TypedProbe
import S3.Proved

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem layout_emptyM (lay : Int → W) : Layout Store.empty lay :=
  ⟨wf_empty, fun p n h => by simp [Store.empty] at h, fun p q n m h => by simp [Store.empty] at h,
    fun p n h => by simp [Store.empty] at h⟩

theorem memRel_emptyM (lay : Int → W) (m : WMem) : MemRel lay Store.empty m := fun p n h => by simp [Store.empty] at h

theorem u32_add_x86_provedM (a : Int) (ha : inRange a = true) {lay : Int → W} {m : WMem}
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
    w = .const (.bits .w32 (BitVec.ofInt 32 a + 2 : BitVec 32)) ∧ ∃ mm,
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
  have hT : (lower2T [] (eU a) []).2.length < 2 ^ 64 := by
    rw [show (lower2T [] (eU a) []).2.length = 1 from rfl]; omega
  have hx := S3.compile_x86_proved [] [] (eU a) b32T [] [] (eU_typed a) (eU_wf a) (eU_fn a) (eU_ok2 a ha) rfl
    (fun _ h => by simp at h) hT .nil (layout_emptyM lay) (memRel_emptyM lay m) hCdef hP hC hb hNm hNt hL hcanon hretc
    hstub hD hrip hlive hNF
  obtain ⟨v, σq, hv, -, -, -, hq, -⟩ := h2 aR σ' (by rw [store_empty_union_right]; exact hs)
  have hwv : w = v := Option.some.inj (hev.symm.trans hv)
  exact ⟨hwv.trans hq, hx.1 aR σ' w hs hev⟩

end Brownfield

#print axioms Brownfield.u32_add_x86_provedM
