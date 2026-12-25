/-
  [row 743 stage 4a, PREDICTIONS-HARDENED-SJ-3: DERIVED from X86Sf.lean by tools/mk_sumcopy_fcvj_s4.py for the HARDENED sum_copy; renames only]
  STATUS-vir row 596 stage 4 (PREDICTIONS-SUMCOPY-X86): sum_copy through the x86 edge, by G (`S3.B.G.compile_x86_noovf`,
  X86Gen.lean) at sum_copy's frame-cap instance, with NO per-program composition (adler's X86Av, re-aimed):
  - `sfj_noFaultP`: S3's NoFaultP for sum_copy's typed instance, carried from greenF's safety half (stage 0b) through their common
    IR program; av_noFaultP's proof text after names;
  - `sumcopy_x86j`: ONE application of G and ONE rewrite by stage 2's value (`sfj_value_typed`). The buffer is a CALLER region (the
    frame, DESIGN-ALLOC's first limit): the driver passes it as the first Γ₀ cap.
-/
import Brownfield.S2B.X86Gen
import Brownfield.S2B.EnvSfj
import Brownfield.S2B.SrcTypedSfj
import Brownfield.S2B.TransferSfj
import Brownfield.NoStick
import Brownfield.StmtId

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB

/-- S3's NoFaultP for sum_copy's typed instance, carried from greenF's safety half over eSf' through their common IR program. -/
theorem sfj_noFaultP (pb p n : Int) (L : Nat) (f g : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hP : (RegionAt p L f ∗ RegionAt pb 16 g) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap pb), .const (.cap p)] (eTySfj n) (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := SFJ.greenF p pb n L f g hn1 hn2 hL hf σ σf hP hd hwf
  have hns := s1_nostick (SFJ.eSf' pb p n) (sfj_frag_eSf' n pb p) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← sfj_lowerT_link n pb p] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨k, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (sfj_frag_typed n pb p) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns k _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨k, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (sfj_frag_typed n pb p) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns k _ hI hst
      simp at he

/-- **sumcopy_x86j.** Every terminating source run of sum_copy's typed frame-cap instance is matched, at some x86 step count, by an
    x86 state R3-related to a word run that ends `done` with the sum of src's first min(n, 16) cells (`bits 32`), or by a resource
    exit. The 16-cell buffer is a CALLER-PROVIDED region pb (the frame; the proved code does not carve it from rsp), passed first;
    nothing is assumed of its contents. From G at sum_copy's instance and ONE rewrite (the value). -/
theorem sumcopy_x86j (pb p n : Int) (L : Nat) (f g : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hP : (RegionAt p L f ∗ RegionAt pb 16 g) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hbR : (σ ⊎ σf).R.lookup pb = some 16) (hsR : (σ ⊎ σf).R.lookup p = some L)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {pr : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γsfj (eTySfj n) []).2 (lower2T Γsfj (eTySfj n) []).1 base)
    (hp : pr = S3.lower3u ilen (lower2T Γsfj (eTySfj n) []).2 (lower2T Γsfj (eTySfj n) []).1 base)
    (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γsfj (eTySfj n) []).2 (lower2T Γsfj (eTySfj n) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γsfj (eTySfj n) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γsfj (eTySfj n) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, pr.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay pb, BitVec.ofNat 64 16, scaleLay p, BitVec.ofNat 64 L] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap pb), .const (.cap p)] (eTySfj n), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C pr Ly (.done ws, m') (X86.runP pr mm cpu) ∧
          VIRC.B.VRel (lower2T Γsfj (eTySfj n) []).2 scaleLay σ' sfjTr (valOf (b32 (sumTo f p (min n 16)))) ws) ∨
        (∃ j Wr, WN (lower2T Γsfj (eTySfj n) []).2 j
            (.run (lower2T Γsfj (eTySfj n) []).1 [scaleLay pb, BitVec.ofNat 64 16, scaleLay p, BitVec.ofNat 64 L] [],
              scaleMem (σ ⊎ σf)) Wr ∧
          S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP pr mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf Γsfj [true, true] (eTySfj n) sfjTr [.const (.cap pb), .const (.cap p)] _
    (sfj_typedB n) (sfj_wfB n) (sfj_fnOk n) (sfj_ok2 n (Brownfield.SR.inRange_of (by omega) (by omega))) (sfj_hlen pb p)
    (sfj_good pb p) (sfj_hT n) (envRel_cap2 hbR hsR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (sfj_noFaultP pb p n L f g hn1 hn2 hL hf σ σf hP hd hw)
    (sfj_srcInRange_typed n pb p (σ ⊎ σf)) a σ' w hs hwv
  rw [(sfj_value_typed pb p n L f g hn1 hn2 hL hf σ σf hP hd hw a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.sfj_noFaultP
#print axioms Brownfield.S2BX.sumcopy_x86j
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.sumcopy_x86j
