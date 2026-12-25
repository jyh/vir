/-
  [row 734 stages 1+2, PREDICTIONS-HARDENED-ZV-1: DERIVED from EnvZv.lean by exact renames for the HARDENED (`--poison-join`) term]
  STATUS-vir row 722 stage 2 (PREDICTIONS-CARES-SIZE-STATICS ZS4): three of S2B `compile_refines_noovf`'s four semantic premises
  for cares_size_fixed's typed instance, as row 588's EnvAv. `EnvRel` is ONE `VRel.cap`, by EnvAv's generic `envRel_cap1`
  (imported, not copied); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here
  (stage 3).
-/
import Brownfield.S2B.EnvAv
import Brownfield.S2B.StaticsZj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **zj_compile_noovf.** cares_size_fixed's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory:
    every returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at
    `bits 64`. The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap1` (name's cap); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem zj_compile_noovf (name : Int) (Ln : Nat) (σ : Store)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup name = some Ln)
    (hsrc : SrcInRange (instL 0 [.const (.cap name)] eTyJ, σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap name)] eTyJ, σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γzj eTyJ []).2 n
          (.run (lower2T Γzj eTyJ []).1 [scaleLay name, BitVec.ofNat 64 Ln] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γzj eTyJ []).2 scaleLay σ' zjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γzj [true] eTyJ zjTr [.const (.cap name)] _
    zj_typedB zj_wfB zj_fnOk zj_ok2 (zj_hlen name) (zj_good name)
    zj_hT (envRel_cap1 hb) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.zj_compile_noovf
