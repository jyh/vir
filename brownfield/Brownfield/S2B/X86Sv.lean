/-
  STATUS-vir row 585 stage 4 (PREDICTIONS-STRLCPY-X86 SX2, SX3): strlcpy's compiled x86 run returns strlcpy's value. crc32's X86Cv,
  re-aimed.
  - `sv_noFaultP`: S3's source premise NoFaultP for the typed instance, from strlcpy's green SAFETY triple over `eSv'` (stage 0b),
    which has the SAME IR program (`sv_lowerT_link`), through `s1_nostick` as cv_noFaultP.
  - `strlcpy_x86`: compile_x86_proved's own composition (s2_init, lift3u, word_no_fault, over the THIN chain and S3's B variants),
    on stage 4's word run, which already ends `.done`; the x86-layout hypotheses are parameters, as in compile_x86_proved.
-/
import Brownfield.S2B.InstSv
import Brownfield.S3T.Proved
import Brownfield.NoStick

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)

/-- S3's NoFaultP for strlcpy's typed instance, carried from the green safety triple over eSv' through their common IR program. -/
theorem sv_noFaultP (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld) (hLs : Ls < 2 ^ 63)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0)
    (σ σf : Store) (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap s), .const (.cap d)] (eTyS dsize) (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := SV.strlcpy_cv_safe d s dsize Ls Ld fs fd hds hLs hnul σ σf hP hd hwf
  have hns := s1_nostick (SV.eSv' d s dsize) (sv_frag_eSv' dsize s d) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← sv_lowerT_link dsize s d] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k, σ'', hI, hst⟩ := (s1_refines _ (sv_frag_typed dsize s d) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (sv_frag_typed dsize s d) (σ ⊎ σf))
      obtain ⟨c', ρ, k, σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **strlcpy_x86.** Every terminating source run of strlcpy's typed instance is matched, at some x86 step count, by an x86 state
    R3-related to a word run that ends `done` with strlcpy's value L (src's string length), or by a resource exit
    (compile_x86_proved's escape). The x86 layout is `Ly`; the cpu is `cpu`. -/
theorem strlcpy_x86 (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int)
    (hdsR : inRange dsize = true) (hds : 0 ≤ dsize ∧ dsize ≤ Ld)
    (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L)
    (σ σf : Store) (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hsR : (σ ⊎ σf).R.lookup s = some Ls) (hdR : (σ ⊎ σf).R.lookup d = some Ld)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γs (eTyS dsize) []).2 (lower2T Γs (eTyS dsize) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γs (eTyS dsize) []).2 (lower2T Γs (eTyS dsize) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γs (eTyS dsize) []).2 (lower2T Γs (eTyS dsize) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γs (eTyS dsize) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γs (eTyS dsize) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay s, BitVec.ofNat 64 Ls, scaleLay d, BitVec.ofNat 64 Ld] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γs (eTyS dsize) []).2 scaleLay σ' svTr
            (valOf (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂)) ws) ∨
        (∃ j Wr, WN (lower2T Γs (eTyS dsize) []).2 j
            (.run (lower2T Γs (eTyS dsize) []).1 [scaleLay s, BitVec.ofNat 64 Ls, scaleLay d, BitVec.ofNat 64 Ld] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  obtain ⟨hL', hM⟩ := loader_ok hw hpl hcl
  have hLsB : Ls ≤ 2 ^ 60 := by have := hpl s Ls hsR; omega
  have hNF := sv_noFaultP d s dsize Ls Ld fs fd hds (by omega) ⟨L, hL0, hLL, hLz⟩ σ σf hP hd hw
  have h0 := VIRC.B.s2_init Γs [true, true] (eTyS dsize) svTr
    (([.const (.cap s), .const (.cap d)] : List Atom₂).map valOf) _ (sv_typedB dsize) (sv_wfB dsize) (sv_fnOk dsize)
    (sv_ok2 dsize hdsR) (envRel_cap2 hsR hdR) hL' hM
  intro a σ' w hs hwv
  obtain ⟨k, ws, m', hrun, hv⟩ := Brownfield.S2BI.strlcpy_cv_compiled d s dsize Ls Ld fs fd L hdsR hds hL0 hLL hLz hLn σ σf
    hP hd hw hpl hcl hsR hdR a σ' w hs hwv
  obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := S3.B.lift3u
    (I₀ := (.run (lowerT (eTyS dsize)) (([.const (.cap s), .const (.cap d)] : List Atom₂).map valOf) [], σ ⊎ σf))
    hCdef hp hC hbytes (sv_hT dsize) hNm hNt hLy hcanon hretc hstub hD hrip h0 hlive
    (fun k W₁ hk => S3.B.word_no_fault Γs [true, true] (eTyS dsize) svTr [.const (.cap s), .const (.cap d)] _
      (sv_typedB dsize) (sv_wfB dsize) (sv_fnOk dsize) (sv_ok2 dsize hdsR) (sv_hlen s d) (sv_good s d)
      (sv_hT dsize) (envRel_cap2 hsR hdR) hL' hM hNF hk) hrun
  · exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩
  · exact ⟨mm, .inr hr⟩

end Brownfield.S2BX

#check @Brownfield.S2BX.strlcpy_x86
#print axioms Brownfield.S2BX.sv_noFaultP
#print axioms Brownfield.S2BX.strlcpy_x86
