/-
  STATUS-vir row 722 cares_encode stage 4, the TIGHT variant (PREDICTIONS-CARES-ENCODE-X86-TIGHT WY1–WY3): c-ares 1.11.0's
  VULNERABLE writer's VALUE through the x86 edge in a TIGHT room (|(enc s).1| ≤ Lq), by G at its instance: X86Ev re-aimed by
  tools/mk_cares_encode_x86_tight.py at stage 2's `wv_value_typed_tight`. The version corollary (row 709's `cares_versions` at
  x86) gives this writer a region of its size function's length cntK, which can be shorter than z + 2. X86Ev is not edited:
  - `wv_noFaultPVT`: S3's NoFaultP for the typed instance from the TIGHT value triple's safety half over eEv';
  - `cares_p1_x86_value_tight`: ONE application of G and ONE rewrite by `wv_value_typed_tight`.
-/
import Brownfield.S2B.X86Gen
import Brownfield.S2B.EnvEv
import Brownfield.S2B.SrcTypedEv
import Brownfield.S2B.TransferEv
import Brownfield.NoStick
import Brownfield.StmtId

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR put)
open Brownfield.CS (bv32 enc retC)
open Brownfield.CP (labsLt)

/-- S3's NoFaultP for the 1.11.0 writer's typed instance, from the cap-var TIGHT VALUE triple's safety half over eEv' (X86Fv's
    text, the triple changed). -/
theorem wv_noFaultPVT (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap name), .const (.cap q0)] eTyW (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := EV.cares_p1_cv_value_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hwf
  have hns := s1_nostick (EV.eEv' q0 name) (wv_frag_eEv' name q0) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← wv_lowerT_link name q0] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (wv_frag_typed name q0) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (wv_frag_typed name q0) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **cares_p1_x86_value_tight.** Every terminating source run of c-ares 1.11.0's VULNERABLE writer's typed instance is matched,
    at some x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to retC (enc s)
    (`bits 32`; s is name's bytes before its first zero), or by a resource exit, when name's first zero byte is at z inside its
    region, every label is shorter than 2^31, and q0's region has room for the bytes enc writes (the TIGHT room). From G at the
    instance and ONE rewrite by wv_value_typed_tight. -/
theorem cares_p1_x86_value_tight (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln) (hqR : (σ ⊎ σf).R.lookup q0 = some Lq)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base)
    (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γw eTyW []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γw eTyW []).2 scaleLay σ' wvTr
            (valOf (bv32 (retC (enc (bsR name fn z 0))))) ws) ∨
        (∃ j Wr, WN (lower2T Γw eTyW []).2 j
            (.run (lower2T Γw eTyW []).1 [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] [],
              scaleMem (σ ⊎ σf)) Wr ∧
          S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf Γw [true, true] eTyW wvTr [.const (.cap name), .const (.cap q0)] _
    wv_typedB wv_wfB wv_fnOk wv_ok2 (wv_hlen name q0) (wv_good name q0)
    wv_hT (envRel_cap2 hnR hqR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (wv_noFaultPVT q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hw)
    (wv_srcInRange_typed name q0 Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) a σ' w hs hwv
  rw [(wv_value_typed_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hw a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.wv_noFaultPVT
#print axioms Brownfield.S2BX.cares_p1_x86_value_tight
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_p1_x86_value_tight
