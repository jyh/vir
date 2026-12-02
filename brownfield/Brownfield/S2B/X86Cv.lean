/-
  STATUS-vir row 580 (b) (PREDICTIONS-S2B-COMPOSE): crc32_z's compiled x86 run returns crc32_z's value.
  - `cv_noFaultP`: S3's source premise NoFaultP for the typed instance, from crc32's green triple over `eCv'` (row 567), which has
    the SAME IR program (`cv_lowerT_link`): a fault, or a `ret` that does not evaluate, would leave that IR program stuck at a `.run`
    state, and `s1_nostick` on eCv' says it never is.
  - `crc32_x86`: compile_x86_proved's own composition (s2_init, lift3u, word_no_fault, over the THIN chain and S3's B variants), on
    stage 4's word run, which already ends `.done`; the x86-layout hypotheses are parameters, as in compile_x86_proved.
-/
import Brownfield.S2B.InstCv
import Brownfield.S3T.Proved
import Brownfield.NoStick

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

/-- S3's NoFaultP for crc32_z's typed instance, carried from the green triple over eCv' through their common IR program. -/
theorem cv_noFaultP (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap g), .const (.cap b)] (eTy crc len) (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := CVV.crc32_cv_value crc len b g Lb fb fg hlen hinit σ σf hP hd hwf
  have hns := s1_nostick (CVS.eCv' crc b len g) (cv_frag_eCv' crc len g b) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← cv_lowerT_link crc len g b] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k, σ'', hI, hst⟩ := (s1_refines _ (cv_frag_typed crc len g b) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (cv_frag_typed crc len g b) (σ ⊎ σf))
      obtain ⟨c', ρ, k, σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **crc32_x86.** Every terminating source run of crc32_z's typed instance is matched, at some x86 step count, by an x86 state
    R3-related to a word run that ends `done` with crc32_z's value, or by a resource exit (compile_x86_proved's escape). -/
theorem crc32_x86 (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hcrc : inRange crc = true) (hlenR : inRange len = true) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hg : (σ ⊎ σf).R.lookup g = some 256) (hb : (σ ⊎ σf).R.lookup b = some Lb)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γc (eTy crc len) []).2 (lower2T Γc (eTy crc len) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γc (eTy crc len) []).2 (lower2T Γc (eTy crc len) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γc (eTy crc len) []).2 (lower2T Γc (eTy crc len) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γc (eTy crc len) []).1 ≤ L.bufN)
    (hNt : ∀ x ∈ (lower2T Γc (eTy crc len) []).2, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] (scaleMem (σ ⊎ σf)) s)
    (hrip : s.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p L (.done ws, m') (X86.runP p mm s) ∧
          VIRC.B.VRel (lower2T Γc (eTy crc len) []).2 scaleLay σ' cvTr
            (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws) ∨
        (∃ j Wr, WN (lower2T Γc (eTy crc len) []).2 j
            (.run (lower2T Γc (eTy crc len) []).1 [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy L Wr.1 ∧ S3.ResExit L (X86.runP p mm s)) := by
  obtain ⟨hL', hM⟩ := loader_ok hw hpl hcl
  have hNF := cv_noFaultP crc len g b Lb fb fg hlen hinit σ σf hP hd hw
  have h0 := VIRC.B.s2_init Γc [true, true] (eTy crc len) cvTr
    (([.const (.cap g), .const (.cap b)] : List Atom₂).map valOf) _ (cv_typedB crc len) (cv_wfB crc len) (cv_fnOk crc len)
    (cv_ok2 crc len hcrc hlenR) (envRel_cap2 hg hb) hL' hM
  intro a σ' w hs hwv
  obtain ⟨k, ws, m', hrun, hv⟩ := Brownfield.S2BI.crc32_cv_compiled crc len g b Lb fb fg hcrc hlenR hlen hinit σ σf hP hd hw
    hpl hcl hg hb a σ' w hs hwv
  obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := S3.B.lift3u
    (I₀ := (.run (lowerT (eTy crc len)) (([.const (.cap g), .const (.cap b)] : List Atom₂).map valOf) [], σ ⊎ σf))
    hCdef hp hC hbytes (cv_hT crc len) hNm hNt hL hcanon hretc hstub hD hrip h0 hlive
    (fun k W₁ hk => S3.B.word_no_fault Γc [true, true] (eTy crc len) cvTr [.const (.cap g), .const (.cap b)] _
      (cv_typedB crc len) (cv_wfB crc len) (cv_fnOk crc len) (cv_ok2 crc len hcrc hlenR) (cv_hlen g b) (cv_good g b)
      (cv_hT crc len) (envRel_cap2 hg hb) hL' hM hNF hk) hrun
  · exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩
  · exact ⟨mm, .inr hr⟩

end Brownfield.S2BX

#check @S3.B.compile_x86_proved
#check @Brownfield.S2BX.crc32_x86
#print axioms Brownfield.S2BX.cv_noFaultP
#print axioms Brownfield.S2BX.crc32_x86
