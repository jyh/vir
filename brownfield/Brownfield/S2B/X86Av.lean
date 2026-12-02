/-
  STATUS-vir row 588 stage 4 (PREDICTIONS-ADLER-X86): adler32_z through the x86 edge, by G (`S3.B.G.compile_x86_noovf`,
  X86Gen.lean, row 583 step 1) at adler's instance, with NO per-program composition:
  - `av_noFaultP`: S3's NoFaultP for adler's typed instance, carried from the green safety triple over `eAv'` (stage 0b) through
    their common IR program; row 586's uv_noFaultP proof text after names;
  - `adler_x86`: every terminating source run of adler's typed instance is matched, at some x86 step count, by an x86 state
    R3-related to a word run that ends `done` with zlib's Adler-32 (AdlerSpec's `adlerVal`, `bits 64`), or by a resource exit.
    Its proof is ONE application of G and ONE rewrite by stage 2's value (`av_value_typed`), as row 583's unesc_x86_of_gen.
-/
import Brownfield.S2B.X86Gen
import Brownfield.S2B.EnvAv
import Brownfield.S2B.SrcTypedAv
import Brownfield.S2B.TransferAv
import Brownfield.NoStick

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB

/-- S3's NoFaultP for adler's typed instance, carried from the green safety triple over eAv' through their common IR program. -/
theorem av_noFaultP (adler b : Int) (len L : Nat) (f : Int → Int) (hlen : len < 2 ^ 64) (hL : len ≤ L)
    (σ σf : Store) (hP : RegionAt b L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap b)] (eTyA adler len) (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := AV.adler_cv_safe adler b len L f ⟨Int.natCast_nonneg _, by exact_mod_cast hlen⟩
    (by exact_mod_cast hL) σ σf hP hd hwf
  have hns := s1_nostick (AV.eAv' adler b len) (av_frag_eAv' adler len b) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← av_lowerT_link adler len b] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (av_frag_typed adler len b) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (av_frag_typed adler len b) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **adler_x86.** Every terminating source run of adler32_z's typed instance is matched, at some x86 step count, by an x86 state
    R3-related to a word run that ends `done` with zlib's Adler-32 of the len cells at buf continued from adler (`bits 64`), or by
    a resource exit. buf holds a capability: T's C2 (buf ≠ Z_NULL). From G at adler's instance and ONE rewrite (the value). -/
theorem adler_x86 (adler b : Int) (len L : Nat) (f : Int → Int)
    (haR : inRange adler = true) (hlR : inRange (len : Int) = true) (hlen : len < 2 ^ 64) (hL : len ≤ L)
    (hb0 : len = 1 → (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521)
    (σ σf : Store) (hP : RegionAt b L f σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hbR : (σ ⊎ σf).R.lookup b = some L)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γa (eTyA adler len) []).2 (lower2T Γa (eTyA adler len) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γa (eTyA adler len) []).2 (lower2T Γa (eTyA adler len) []).1 base)
    (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γa (eTyA adler len) []).2 (lower2T Γa (eTyA adler len) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γa (eTyA adler len) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γa (eTyA adler len) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay b, BitVec.ofNat 64 L] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap b)] (eTyA adler len), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γa (eTyA adler len) []).2 scaleLay σ' avTr
            (valOf (.const (.bits .w64 (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len))) : Atom₂)) ws) ∨
        (∃ j Wr, WN (lower2T Γa (eTyA adler len) []).2 j
            (.run (lower2T Γa (eTyA adler len) []).1 [scaleLay b, BitVec.ofNat 64 L] [], scaleMem (σ ⊎ σf)) Wr ∧
          S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf Γa [true] (eTyA adler len) avTr [.const (.cap b)] _
    (av_typedB adler len) (av_wfB adler len) (av_fnOk adler len) (av_ok2 adler len haR hlR) (av_hlen b) (av_good b)
    (av_hT adler len) (envRel_cap1 hbR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (av_noFaultP adler b len L f hlen hL σ σf hP hd hw)
    (av_srcInRange_typed adler len b L (σ ⊎ σf) hbR (by have := hpl b L hbR; omega)) a σ' w hs hwv
  rw [(av_value_typed adler b L f len hlen hL hb0 σ σf hP hd hw a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.av_noFaultP
#print axioms Brownfield.S2BX.adler_x86
