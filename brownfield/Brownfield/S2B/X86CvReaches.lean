/-
  STATUS-vir row 991, addendum 3 (PREDICTIONS-TOTAL-OF): zlib's crc32_z, compiled, REACHES the CRC-32 of its buffer. `crc32_x86_total` with room
  for 258 words of ENV and 3 frames of STACK, the same for every length, and no alternative left: `cv_roomy` is RoomTail.lean's Boolean on the
  program's code, which the kernel evaluates with crc and len left as variables.
-/
import Brownfield.RoomTail
import Brownfield.S2B.WRunOk
import Brownfield.S2B.X86CvTotal

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

set_option maxRecDepth 200000 in
/-- crc32_z's code calls only in tail position; no block needs more than 258 words of ENV and 1 frame. -/
theorem cv_roomy (crc len : Int) :
    RT.roomy 12 258 1 (lower2T Γc (eTy crc len) []).2 (lower2T Γc (eTy crc len) []).1 4 = true := by
  by_kernel

/-- **crc32_x86_reaches.** From any buffer and any length within it, the compiled crc32_z reaches, after some number of x86 steps, a state
    that holds the CRC-32 of the buffer, with the buffer and the table unchanged. -/
theorem crc32_x86_reaches (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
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
    (hrip : s.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a)
    (hEnv : 8 * 258 ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∃ σq mm, (RegionAt b Lb fb ∗ RegionAt g 256 fg) σq ∧ Store.Disj σq σf ∧
      (∃ ws m', S3.R3 C p L (.done ws, m') (X86.runP p mm s) ∧
          VIRC.B.VRel (lower2T Γc (eTy crc len) []).2 scaleLay (σq ⊎ σf) cvTr
            (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws) := by
  obtain ⟨σq, mm, hR, hdq, h⟩ := crc32_x86_total crc len g b Lb fb fg hcrc hlenR hlen hinit σ σf hP hd hw hpl hcl hg hb hCdef hp hC hbytes hNm hNt
    hL hcanon hretc hstub hD hrip hlive
  rcases h with h | ⟨j, Wr, hW, hr, -⟩
  · exact ⟨σq, mm, hR, hdq, h⟩
  · exact absurd hr (RT.roomy_noRes (cv_roomy crc len) rfl hEnv hStk j Wr hW)

end Brownfield.S2BX

#print axioms Brownfield.S2BX.cv_roomy
#print axioms Brownfield.S2BX.crc32_x86_reaches
