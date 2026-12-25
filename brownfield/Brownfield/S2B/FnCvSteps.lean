/-
  STATUS-vir row 999 (PREDICTIONS-PARAMS-STEPS): the ONE program of crc32_z answers within 3458 + 296 * len steps of the x86 model, for every crc and len that the premises admit.
  `crc32_x86_fn`'s statement with the number in it, written by a script from that one. The bound on the word runs is `f_cheap`, row 994's, unchanged.
-/
import Brownfield.ParamsSteps
import Brownfield.S2B.FnCv
import Brownfield.S2B.X86CvFast

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

/-- **crc32_x86_fn_steps.** -/
theorem crc32_x86_fn_steps (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hcrc : inRange crc = true) (hlenR : inRange len = true) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hg : (σ ⊎ σf).R.lookup g = some 256) (hb : (σ ⊎ σf).R.lookup b = some Lb)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen cvFnT cvFnP base)
    (hp : p = S3.lower3u ilen cvFnT cvFnP base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C cvFnT cvFnP) < 2 ^ 64)
    (hNm : S3.needW cvFnP ≤ L.bufN)
    (hNt : ∀ x ∈ cvFnT, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb, BitVec.ofInt 64 crc, BitVec.ofInt 64 len] (scaleMem (σ ⊎ σf)) s)
    (hrip : s.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a)
    (hEnv : 8 * 258 ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∃ σ' mm, mm ≤ 3458 + 296 * (BitVec.ofInt 64 len).toNat ∧ (∃ ws m', S3.R3 C p L (.done ws, m') (X86.runP p mm s) ∧
          VIRC.B.VRel (lower2T Γc (eTy crc len) []).2 scaleLay σ' cvTr
            (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws) := by
  obtain ⟨a, w, σ', hs, hwv⟩ := Brownfield.S2BX.cv_typed_halts crc len b g Lb fb fg hlen hinit σ σf hP hd hw
  have hB : (BitVec.ofInt 64 len).toNat ≤ 2 ^ 60 := by have := hpl b Lb hb; omega
  obtain ⟨mm, hmm, ws, m', hR, hv, -⟩ := PA.compile_x86_steps_fn (hB := f_cheap crc len _ rfl _) (hT' := cvFnT_eq crc len) (hPin := cvFnP_eq crc len) (hPok := cvFnP_ok) (hroom := cvFnP_roomy) (hn := rfl) (hEnv := hEnv) (hStk := hStk) Γc [true, true] (eTy crc len) cvTr [.const (.cap g), .const (.cap b)] _
    (cv_typedB crc len) (cv_wfB crc len) (cv_fnOk crc len) (cv_ok2 crc len hcrc hlenR) (cv_hlen g b) (cv_good g b)
    (cv_hT crc len) (envRel_cap2 hg hb) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hL hcanon hretc hstub hD hrip hlive
    (cv_noFaultP crc len g b Lb fb fg hlen hinit σ σf hP hd hw)
    (Brownfield.S2BS.cv_srcInRange_typed crc len g b (σ ⊎ σf) hB) a σ' w hs hwv
  rw [(cv_value_typed crc len b g Lb fb fg hlen hinit σ σf hP hd hw a w σ' hs hwv).1] at hv
  exact ⟨σ', mm, by omega, ws, m', hR, hv⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.crc32_x86_fn_steps
