/-
  [row 745 D6 stage 4a, PREDICTIONS-HARDENED-UJ-3: DERIVED from X86Uv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) loop; then by hand: `hbyte` on uj_noFaultP and unesc_x86j, passed at each use; `args_of_seg` is X86Uv's, imported]
  STATUS-vir row 586 stage 4 (PREDICTIONS-SUDO-D6-X86 UX2, UX3): D6's compiled x86 run returns D6's value. strlcpy's X86Sv,
  re-aimed.
  - `args_of_seg` (X86Uv's, imported, not redeclared): the VALUE's segment hypothesis gives the SAFETY triple's Args (each Seg cons supplies Args's witness; NoZr is
    dropped), so `unesc_x86j` takes the value's hypotheses only.
  - `uj_noFaultP`: S3's source premise NoFaultP for the typed instance, from D6's green SAFETY triple over `eUj'` (stage 0b), which
    has the SAME IR program (`uj_lowerT_link`), through `s1_nostick` as sv_noFaultP.
  - `unesc_x86j`: compile_x86_proved's own composition (s2_init, lift3u, word_no_fault, over the THIN chain and S3's B variants), on
    stage 4's word run, which already ends `.done`; the x86-layout hypotheses are parameters. The result is a POINTER: two words
    through `VRel.pair`.
-/
import Brownfield.S2B.InstUj
import Brownfield.S2B.X86Uv
import Brownfield.S3T.Proved
import Brownfield.NoStick

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SD (Args Seg joinS vOfP)

/-- S3's NoFaultP for D6's typed instance, carried from the green safety triple over eUj' through their common IR program. -/
theorem uj_noFaultP (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : BitVec.ofInt 64 k ≠ 0) (hargs : Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat) (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap fr), .const (.cap ua)] (eTyUj size k) (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := UJ.unesc_packed_cvj_safe ua fr size k Lu Lf fu ff hsz hk hargs hbyte σ σf hP hd hwf
  have hns := s1_nostick (UJ.eUj' ua size fr k) (uj_frag_eUj' size k fr ua) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← uj_lowerT_link size k fr ua] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (uj_frag_typed size k fr ua) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (uj_frag_typed size k fr ua) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **unesc_x86j.** Every terminating source run of D6's typed instance (sudo's FIXED unescape loop over k packed arguments) is
    matched, at some x86 step count, by an x86 state R3-related to a word run that ends `done` with D6's value, or by a resource
    exit (compile_x86_proved's escape). The value is user_args itself (`pair (bool true) (int 0)`) when the joined output fits
    size, else NULL: two words. The x86 layout is `Ly`; the cpu is `cpu`. -/
theorem unesc_x86j (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hszR : inRange size = true) (hkR : inRange k = true)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hfR : (σ ⊎ σf).R.lookup fr = some Lf) (huR : (σ ⊎ σf).R.lookup ua = some Lu)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γuj (eTyUj size k) []).2 (lower2T Γuj (eTyUj size k) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γuj (eTyUj size k) []).2 (lower2T Γuj (eTyUj size k) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γuj (eTyUj size k) []).2 (lower2T Γuj (eTyUj size k) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γuj (eTyUj size k) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γuj (eTyUj size k) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUj size k), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γuj (eTyUj size k) []).2 scaleLay σ' ujTr
            (valOf (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) ws) ∨
        (∃ j Wr, WN (lower2T Γuj (eTyUj size k) []).2 j
            (.run (lower2T Γuj (eTyUj size k) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  obtain ⟨hL', hM⟩ := loader_ok hw hpl hcl
  have hk0 : BitVec.ofInt 64 k ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact hne (List.eq_nil_of_length_eq_zero (by simpa using hk.symm))
  have hNF := uj_noFaultP ua fr size k Lu Lf fu ff hsz hk0 (by rw [hk]; exact args_of_seg hseg) hbyte σ σf hP hd hw
  have h0 := VIRC.B.s2_init Γuj [true, true] (eTyUj size k) ujTr
    (([.const (.cap fr), .const (.cap ua)] : List Atom₂).map valOf) _ (uj_typedB size k) (uj_wfB size k) (uj_fnOk size k)
    (uj_ok2 size k hszR hkR) (envRel_cap2 hfR huR) hL' hM
  intro a σ' w hs hwv
  obtain ⟨n, ws, m', hrun, hv⟩ := Brownfield.S2BI.unesc_cvj_compiled ua fr size k Lu Lf fu ff zs hszR hkR hsz hk hne hseg hbyte σ σf
    hP hd hw hpl hcl hfR huR a σ' w hs hwv
  obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := S3.B.lift3u
    (I₀ := (.run (lowerT (eTyUj size k)) (([.const (.cap fr), .const (.cap ua)] : List Atom₂).map valOf) [], σ ⊎ σf))
    hCdef hp hC hbytes (uj_hT size k) hNm hNt hLy hcanon hretc hstub hD hrip h0 hlive
    (fun j W₁ hj => S3.B.word_no_fault Γuj [true, true] (eTyUj size k) ujTr [.const (.cap fr), .const (.cap ua)] _
      (uj_typedB size k) (uj_wfB size k) (uj_fnOk size k) (uj_ok2 size k hszR hkR) (uj_hlen fr ua) (uj_good fr ua)
      (uj_hT size k) (envRel_cap2 hfR huR) hL' hM hNF hj) hrun
  · exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩
  · exact ⟨mm, .inr hr⟩

end Brownfield.S2BX

#check @Brownfield.S2BX.unesc_x86j
#print axioms Brownfield.S2BX.uj_noFaultP
#print axioms Brownfield.S2BX.unesc_x86j
