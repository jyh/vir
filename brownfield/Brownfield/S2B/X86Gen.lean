/-
  STATUS-vir row 583 step 1 (PREDICTIONS-X86-GEN; SURVEY-STMT-ID Addendum 1): the generic no-ovf composition G.
  - `S3.B.G.compile_x86_noovf`: compile_x86_proved's binders (Brownfield/S3T/Proved.lean, verbatim) with `hsrc` added; its conclusion
    is compile_x86_proved's FIRST conjunct with C3's two STRUCTURAL changes made, (a) `∃ W'` eliminated into `(.done ws, m')` and
    (b) the `.ovf` disjunct gone, by the composition crc32_x86, strlcpy_x86 and unesc_x86 each re-prove.
  - `Brownfield.S2BX.unesc_x86_of_gen`: unesc_x86's statement, proved from G at D6's instance by ONE rewrite, the value (C3's change
    (c)). The premises' discharges are terms inside the one application.
  Nested in `S3.B` so names resolve innermost-first exactly as in Proved.lean.
-/
import Brownfield.S2B.X86Uv

namespace S3.B.G
open VIRC VIRL1 VIRL2 X86

/-- **G.** compile_x86_proved's first conjunct, with no `.ovf` branch: given SrcInRange, every returning source run is matched by an
    x86 state R3-related to a `.done ws` word state whose words are VRel-related to the returned value, or by the resource exit. -/
theorem compile_x86_noovf {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂) (τ : Ty₂)
    (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasTypeB Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : VIRC.B.EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOfU ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base)
    (hp : p = lower3u ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1) < 2 ^ 64)
    (hNm : needW (lower2T Γ₀ e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T Γ₀ e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L ρw₀ m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) (hP : NoFaultP vs e σ)
    (hsrc : SrcInRange (instL 0 vs e, σ)) :
    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s)) := by
  have h0 := VIRC.B.s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  intro a σ' w hs hw'
  obtain ⟨k, ws, m', hrun, hv⟩ :=
    VIRC.B.compile_refines_noovf Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hsrc a σ' w hs hw'
  obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := lift3u (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hCdef hp hC hb hT hNm hNt hL hcanon
    hretc hstub hD hrip h0 hlive (fun k W₁ hk => word_no_fault Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm hP hk) hrun
  · exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩
  · exact ⟨mm, .inr hr⟩

end S3.B.G

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SD (Seg joinS vOfP)

/-- unesc_x86's statement, character for character, from G at D6's instance and ONE rewrite (the value). -/
theorem unesc_x86_of_gen (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hszR : inRange size = true) (hkR : inRange k = true)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hfR : (σ ⊎ σf).R.lookup fr = some Lf) (huR : (σ ⊎ σf).R.lookup ua = some Lu)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γu (eTyU size k) []).2 (lower2T Γu (eTyU size k) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γu (eTyU size k) []).2 (lower2T Γu (eTyU size k) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γu (eTyU size k) []).2 (lower2T Γu (eTyU size k) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γu (eTyU size k) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γu (eTyU size k) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γu (eTyU size k) []).2 scaleLay σ' uvTr
            (valOf (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) ws) ∨
        (∃ j Wr, WN (lower2T Γu (eTyU size k) []).2 j
            (.run (lower2T Γu (eTyU size k) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf Γu [true, true] (eTyU size k) uvTr [.const (.cap fr), .const (.cap ua)] _
    (uv_typedB size k) (uv_wfB size k) (uv_fnOk size k) (uv_ok2 size k hszR hkR) (uv_hlen fr ua) (uv_good fr ua)
    (uv_hT size k) (envRel_cap2 hfR huR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (uv_noFaultP ua fr size k Lu Lf fu ff hsz
      (by intro h0; rw [h0] at hk; exact hne (List.eq_nil_of_length_eq_zero (by simpa using hk.symm)))
      (by rw [hk]; exact args_of_seg hseg) σ σf hP hd hw)
    (uv_srcInRange_typed size k fr ua Lf (σ ⊎ σf) hfR (by have := hpl fr Lf hfR; omega)) a σ' w hs hwv
  rw [(uv_value_typed ua fr size k Lu Lf fu ff zs hsz hk hne hseg σ σf hP hd hw a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩

end Brownfield.S2BX

#print axioms S3.B.G.compile_x86_noovf
#print axioms Brownfield.S2BX.unesc_x86_of_gen
