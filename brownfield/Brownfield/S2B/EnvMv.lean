/-
  STATUS-vir row 600 stage 2 (PREDICTIONS-M2-STATICS MS2): three of S2B `compile_refines_noovf`'s four semantic premises for m2's
  typed instance, as D6's EnvUv. `EnvRel` is two `VRel.cap`s by the generic `envRel_cap2` (from's cap first, Γ₀'s order); `Layout`
  and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsMv

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **mv_compile_noovf.** m2's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning ⟶₂
    run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `prod tbool tint` (the
    pointer). The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (from's cap fr first); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem mv_compile_noovf (size fr ua : Int) (Lf Lu : Nat) (σ : Store) (hsz : inRange size = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hf : σ.R.lookup fr = some Lf) (hu : σ.R.lookup ua = some Lu)
    (hsrc : SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyM size), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyM size), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γm (eTyM size) []).2 n
          (.run (lower2T Γm (eTyM size) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γm (eTyM size) []).2 scaleLay σ' mvTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γm [true, true] (eTyM size) mvTr [.const (.cap fr), .const (.cap ua)] _
    (mv_typedB size) (mv_wfB size) (mv_fnOk size) (mv_ok2 size hsz) (mv_hlen fr ua) (mv_good fr ua)
    (mv_hT size) (envRel_cap2 hf hu) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.mv_compile_noovf
