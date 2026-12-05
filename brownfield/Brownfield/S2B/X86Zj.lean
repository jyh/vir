/-
  [row 734 stage 4a, PREDICTIONS-HARDENED-ZV-3: DERIVED from X86Zv.lean by exact renames for the HARDENED term; then by hand: `hbyte`]
  STATUS-vir row 722 stage 4 (PREDICTIONS-CARES-SIZE-X86 ZX1–ZX3): c-ares 1.12.0's cares_size_fixed VALUE through the x86 edge, by
  G (`S3.B.G.compile_x86_noovf`) at its instance. Drafted by hand from two scored files, X86Up and X86Av are not edited:
  - `zj_noFaultPV`: S3's NoFaultP for the typed instance from the cap-var VALUE triple's safety half over eZj' (p1's up_noFaultPV
    text, the triple changed): cares_size_fixed has no separate safety triple, so the value triple carries the no-fault half;
  - `cares_size_x86j_value`: ONE application of G and ONE rewrite by stage 2's value (`zj_value_typed`), adler_x86's shape with ONE
    cap (`envRel_cap1`) and NO range hypotheses (the term has no parameters): the compiled code does not fault and returns
    strlen(name) + 2.
-/
import Brownfield.S2B.X86Gen
import Brownfield.S2B.EnvZj
import Brownfield.S2B.SrcTypedZj
import Brownfield.S2B.TransferZj
import Brownfield.NoStick
import Brownfield.StmtId

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)

/-- S3's NoFaultP for cares_size_fixed's typed instance, from the cap-var VALUE triple's safety half over eZj' (p1's
    up_noFaultPV text, the triple changed). -/
theorem zj_noFaultPV (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz63 : z < 2 ^ 63) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : RegionAt name Ln fn σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap name)] eTyJ (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := ZJ.cares_size_cvj_value name z Ln fn hz0 hzL hzero hnz hz63 hbyte σ σf hP hd hwf
  have hns := s1_nostick (ZJ.eZj' name) (zj_frag_eZj' name) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← zj_lowerT_link name] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (zj_frag_typed name) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (zj_frag_typed name) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **cares_size_x86j_value.** Every terminating source run of cares_size_fixed's typed instance is matched, at some x86 step
    count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to strlen(name) + 2 (`bits 64`), or by
    a resource exit, when name's first zero byte is at z inside its region (z < 2^63). From G at the instance and ONE rewrite by
    zj_value_typed. -/
theorem cares_size_x86j_value (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz63 : z < 2 ^ 63) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : RegionAt name Ln fn σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1 base)
    (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γzj eTyJ []).2 (lower2T Γzj eTyJ []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γzj eTyJ []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γzj eTyJ []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap name)] eTyJ, σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γzj eTyJ []).2 scaleLay σ' zjTr
            (valOf (.const (.bits .w64 (BitVec.ofInt 64 (z + 2))) : Atom₂)) ws) ∨
        (∃ j Wr, WN (lower2T Γzj eTyJ []).2 j
            (.run (lower2T Γzj eTyJ []).1 [scaleLay name, BitVec.ofNat 64 Ln] [], scaleMem (σ ⊎ σf)) Wr ∧
          S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf Γzj [true] eTyJ zjTr [.const (.cap name)] _
    zj_typedB zj_wfB zj_fnOk zj_ok2 (zj_hlen name) (zj_good name)
    zj_hT (envRel_cap1 hnR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (zj_noFaultPV name z Ln fn hz0 hzL hzero hnz hz63 hbyte σ σf hP hd hw)
    (zj_srcInRange_typed name Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) a σ' w hs hwv
  rw [(zj_value_typed name z Ln fn hz0 hzL hzero hnz hz63 hbyte σ σf hP hd hw a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.zj_noFaultPV
#print axioms Brownfield.S2BX.cares_size_x86j_value
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_size_x86j_value
