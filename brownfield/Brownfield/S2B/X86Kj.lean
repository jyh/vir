/-
  [row 735 stage 4a, PREDICTIONS-HARDENED-KJ-3: DERIVED from X86Kv.lean by ordered renames for the HARDENED (`--poison-join`) count; then by hand: `hbyte` on kj_noFaultPV and cares_count_x86j_value, passed at its three uses]
  STATUS-vir row 722 cares_count stage 4 (PREDICTIONS-CARES-COUNT-X86 KX1–KX3): c-ares 1.11.0's cares_count VALUE (the
  VULNERABLE count) through the x86 edge, by G (`S3.B.G.compile_x86_noovf`) at its instance. This row's X86Zv (the size
  function), re-aimed by tools/mk_cares_count_x86.py; X86Zv is not edited:
  - `kj_noFaultPV`: S3's NoFaultP for the typed instance from the cap-var VALUE triple's safety half over eKj' (X86Zv's text, the
    triple changed): cares_count has no separate safety triple, so the value triple carries the no-fault half;
  - `cares_count_x86j_value`: ONE application of G and ONE rewrite by stage 2's value (`kj_value_typed`), with ONE cap
    (`envRel_cap1`) and NO range hypotheses (the term has no parameters): the compiled code does not fault and returns cntK.
-/
import Brownfield.S2B.X86Gen
import Brownfield.S2B.EnvKj
import Brownfield.S2B.SrcTypedKj
import Brownfield.S2B.TransferKj
import Brownfield.NoStick
import Brownfield.StmtId

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)
open Brownfield.CK (cntK)

/-- S3's NoFaultP for cares_count's typed instance, from the cap-var VALUE triple's safety half over eKj' (the size
    function's text, the triple changed). -/
theorem kj_noFaultPV (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hK : cntK name fn z < 2 ^ 31) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : RegionAt name Ln fn σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap name)] eTyKj (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := KJ.cares_count_cvj_value name z Ln fn hz0 hzL hzero hnz hK hbyte σ σf hP hd hwf
  have hns := s1_nostick (KJ.eKj' name) (kj_frag_eKj' name) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← kj_lowerT_link name] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (kj_frag_typed name) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (kj_frag_typed name) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **cares_count_x86j_value.** Every terminating source run of cares_count's typed instance is matched, at some x86 step
    count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to cntK (the VULNERABLE count,
    `bits 32`), or by a resource exit, when name's first zero byte is at z inside its region, cntK < 2^31, and every cell of the region is a byte (`hbyte`). From G at the
    instance and ONE rewrite by kj_value_typed. -/
theorem cares_count_x86j_value (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hK : cntK name fn z < 2 ^ 31) (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : RegionAt name Ln fn σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γkj eTyKj []).2 (lower2T Γkj eTyKj []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γkj eTyKj []).2 (lower2T Γkj eTyKj []).1 base)
    (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γkj eTyKj []).2 (lower2T Γkj eTyKj []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γkj eTyKj []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γkj eTyKj []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap name)] eTyKj, σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γkj eTyKj []).2 scaleLay σ' kjTr
            (valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))) : Atom₂)) ws) ∨
        (∃ j Wr, WN (lower2T Γkj eTyKj []).2 j
            (.run (lower2T Γkj eTyKj []).1 [scaleLay name, BitVec.ofNat 64 Ln] [], scaleMem (σ ⊎ σf)) Wr ∧
          S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf Γkj [true] eTyKj kjTr [.const (.cap name)] _
    kj_typedB kj_wfB kj_fnOk kj_ok2 (kj_hlen name) (kj_good name)
    kj_hT (envRel_cap1 hnR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (kj_noFaultPV name z Ln fn hz0 hzL hzero hnz hK hbyte σ σf hP hd hw)
    (kj_srcInRange_typed name Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) a σ' w hs hwv
  rw [(kj_value_typed name z Ln fn hz0 hzL hzero hnz hK hbyte σ σf hP hd hw a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.kj_noFaultPV
#print axioms Brownfield.S2BX.cares_count_x86j_value
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_count_x86j_value
