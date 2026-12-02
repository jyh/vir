/-
  STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US4): three of S2B `compile_refines_noovf`'s four semantic premises for
  D6's typed instance, as strlcpy's EnvSv. `EnvRel` is two `VRel.cap`s by the generic `envRel_cap2` (from's cap first, Γ₀'s
  order); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsUv

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **uv_compile_noovf.** D6's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `prod tbool tint` (the
    pointer). The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (from's cap fr first); `Layout`/`MemRel`
    are `loader_ok`'s. Open: `hsrc`. -/
theorem uv_compile_noovf (size k fr ua : Int) (Lf Lu : Nat) (σ : Store) (hsz : inRange size = true) (hk : inRange k = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hf : σ.R.lookup fr = some Lf) (hu : σ.R.lookup ua = some Lu)
    (hsrc : SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γu (eTyU size k) []).2 n
          (.run (lower2T Γu (eTyU size k) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γu (eTyU size k) []).2 scaleLay σ' uvTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γu [true, true] (eTyU size k) uvTr [.const (.cap fr), .const (.cap ua)] _
    (uv_typedB size k) (uv_wfB size k) (uv_fnOk size k) (uv_ok2 size k hsz hk) (uv_hlen fr ua) (uv_good fr ua)
    (uv_hT size k) (envRel_cap2 hf hu) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.uv_compile_noovf
