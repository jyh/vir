/-
  STATUS-vir row 586 stage 4 (PREDICTIONS-SUDO-D6-X86 UX1): D6's typed instance, compiled by S1∘S2 against the scaled loader:
  every returning ⟶₂ run is matched by a word run that ends `done` with a VRel-related result, and that result is D6's value:
  user_args itself (`pair (bool true) (int 0)`) when the joined output fits size, else NULL, as two words. strlcpy's InstSv,
  re-aimed: stage 2's `uv_compile_noovf`, its `hsrc` discharged by stage 3's `uv_srcInRange_typed` (from's length bounded by
  `Placed`), and the value rewritten by stage 2's `uv_value_typed`.
-/
import Brownfield.S2B.EnvUv
import Brownfield.S2B.SrcTypedUv
import Brownfield.S2B.TransferUv

namespace Brownfield.S2BI
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SD (Seg joinS vOfP)

theorem unesc_cv_compiled (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hszR : inRange size = true) (hkR : inRange k = true)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hfR : (σ ⊎ σf).R.lookup fr = some Lf) (huR : (σ ⊎ σf).R.lookup ua = some Lu) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γu (eTyU size k) []).2 n
          (.run (lower2T Γu (eTyU size k) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
            scaleMem (σ ⊎ σf)) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γu (eTyU size k) []).2 scaleLay σ' uvTr
          (valOf (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) ws := by
  intro a σ' w hs hwv
  have hLfB : Lf ≤ 2 ^ 60 := by have := hpl fr Lf hfR; omega
  obtain ⟨n, ws, m', hrun, hv⟩ := uv_compile_noovf size k fr ua Lf Lu (σ ⊎ σf) hszR hkR hw hpl hcl hfR huR
    (uv_srcInRange_typed size k fr ua Lf (σ ⊎ σf) hfR hLfB) a σ' w hs hwv
  rw [(uv_value_typed ua fr size k Lu Lf fu ff zs hsz hk hne hseg σ σf hP hd hw a w σ' hs hwv).1] at hv
  exact ⟨n, ws, m', hrun, hv⟩

end Brownfield.S2BI

#check @Brownfield.S2BI.unesc_cv_compiled
#print axioms Brownfield.S2BI.unesc_cv_compiled
