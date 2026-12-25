/-
  [row 750 crc32 stage 4a, PREDICTIONS-HARDENED-CJ-2: DERIVED from X86Cv.lean by token renames (tools/mk_crc32_cvj_s4.py) for the HARDENED (`--cap-var --poison-join`) term; then by hand: `hbyte` on cvj_noFaultP and crc32_x86j, passed at every call]
  STATUS-vir row 580 (b) (PREDICTIONS-S2B-COMPOSE): crc32_z's compiled x86 run returns crc32_z's value.
  - `cvj_noFaultP`: S3's source premise NoFaultP for the typed instance, from crc32's green triple over `eCvj'` (row 567), which has
    the SAME IR program (`cvj_lowerT_link`): a fault, or a `ret` that does not evaluate, would leave that IR program stuck at a `.run`
    state, and `s1_nostick` on eCvj' says it never is.
  - `crc32_x86j`: compile_x86_proved's own composition (s2_init, lift3u, word_no_fault, over the THIN chain and S3's B variants), on
    stage 4's word run, which already ends `.done`; the x86-layout hypotheses are parameters, as in compile_x86_proved.
-/
import Brownfield.S2B.InstCvj
import Brownfield.S3T.Proved
import Brownfield.NoStick

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

/-- S3's NoFaultP for crc32_z's typed instance, carried from the green triple over eCvj' through their common IR program. -/
theorem cvj_noFaultP (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cvj_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap g), .const (.cap b)] (eTyj crc len) (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := CVVJ.crc32_cvj_value crc len b g Lb fb fg hbyte hlen hinit σ σf hP hd hwf
  have hns := s1_nostick (CVSJ.eCvj' crc b len g) (cvj_frag_eCvj' crc len g b) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← cvj_lowerT_link crc len g b] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k, σ'', hI, hst⟩ := (s1_refines _ (cvj_frag_typed crc len g b) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (cvj_frag_typed crc len g b) (σ ⊎ σf))
      obtain ⟨c', ρ, k, σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **crc32_x86j.** (Row 750, HARDENED: the plain claim plus `hbyte`, every cell of buf's region a byte.)
    Every terminating source run of crc32_z's typed instance is matched, at some x86 step count, by an x86 state
    R3-related to a word run that ends `done` with crc32_z's value, or by a resource exit (compile_x86_proved's escape). -/
theorem crc32_x86j (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (hcrc : inRange crc = true) (hlenR : inRange len = true) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cvj_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hg : (σ ⊎ σf).R.lookup g = some 256) (hb : (σ ⊎ σf).R.lookup b = some Lb)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γcj (eTyj crc len) []).2 (lower2T Γcj (eTyj crc len) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γcj (eTyj crc len) []).2 (lower2T Γcj (eTyj crc len) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γcj (eTyj crc len) []).2 (lower2T Γcj (eTyj crc len) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γcj (eTyj crc len) []).1 ≤ L.bufN)
    (hNt : ∀ x ∈ (lower2T Γcj (eTyj crc len) []).2, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] (scaleMem (σ ⊎ σf)) s)
    (hrip : s.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p L (.done ws, m') (X86.runP p mm s) ∧
          VIRC.B.VRel (lower2T Γcj (eTyj crc len) []).2 scaleLay σ' cvjTr
            (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws) ∨
        (∃ j Wr, WN (lower2T Γcj (eTyj crc len) []).2 j
            (.run (lower2T Γcj (eTyj crc len) []).1 [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy L Wr.1 ∧ S3.ResExit L (X86.runP p mm s)) := by
  obtain ⟨hL', hM⟩ := loader_ok hw hpl hcl
  have hNF := cvj_noFaultP crc len g b Lb fb fg hbyte hlen hinit σ σf hP hd hw
  have h0 := VIRC.B.s2_init Γcj [true, true] (eTyj crc len) cvjTr
    (([.const (.cap g), .const (.cap b)] : List Atom₂).map valOf) _ (cvj_typedB crc len) (cvj_wfB crc len) (cvj_fnOk crc len)
    (cvj_ok2 crc len hcrc hlenR) (envRel_cap2 hg hb) hL' hM
  intro a σ' w hs hwv
  obtain ⟨k, ws, m', hrun, hv⟩ := Brownfield.S2BI.crc32_cvj_compiled crc len g b Lb fb fg hbyte hcrc hlenR hlen hinit σ σf hP hd hw
    hpl hcl hg hb a σ' w hs hwv
  obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := S3.B.lift3u
    (I₀ := (.run (lowerT (eTyj crc len)) (([.const (.cap g), .const (.cap b)] : List Atom₂).map valOf) [], σ ⊎ σf))
    hCdef hp hC hbytes (cvj_hT crc len) hNm hNt hL hcanon hretc hstub hD hrip h0 hlive
    (fun k W₁ hk => S3.B.word_no_fault Γcj [true, true] (eTyj crc len) cvjTr [.const (.cap g), .const (.cap b)] _
      (cvj_typedB crc len) (cvj_wfB crc len) (cvj_fnOk crc len) (cvj_ok2 crc len hcrc hlenR) (cvj_hlen g b) (cvj_good g b)
      (cvj_hT crc len) (envRel_cap2 hg hb) hL' hM hNF hk) hrun
  · exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩
  · exact ⟨mm, .inr hr⟩

end Brownfield.S2BX

#check @S3.B.compile_x86_proved
#check @Brownfield.S2BX.crc32_x86j
#print axioms Brownfield.S2BX.cvj_noFaultP
#print axioms Brownfield.S2BX.crc32_x86j
