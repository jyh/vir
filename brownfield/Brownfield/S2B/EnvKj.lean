/-
  [row 735 stages 1+2, PREDICTIONS-HARDENED-KJ-1: DERIVED from EnvKv.lean by ordered renames for the HARDENED (`--poison-join`) count]
  STATUS-vir row 722 cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS KS4): three of S2B `compile_refines_noovf`'s four
  semantic premises for cares_count's typed instance, as this row's EnvZv (tools/mk_cares_count_s2.py). `EnvRel` is ONE
  `VRel.cap`, by EnvAv's generic `envRel_cap1` (imported, not copied); `Layout` and `MemRel` are the ported loader's
  (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvAv
import Brownfield.S2B.StaticsKj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **kj_compile_noovf.** cares_count's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory:
    every returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at
    `bits 32`. The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap1` (name's cap); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem kj_compile_noovf (name : Int) (Ln : Nat) (σ : Store)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup name = some Ln)
    (hsrc : SrcInRange (instL 0 [.const (.cap name)] eTyKj, σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap name)] eTyKj, σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γkj eTyKj []).2 n
          (.run (lower2T Γkj eTyKj []).1 [scaleLay name, BitVec.ofNat 64 Ln] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γkj eTyKj []).2 scaleLay σ' kjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γkj [true] eTyKj kjTr [.const (.cap name)] _
    kj_typedB kj_wfB kj_fnOk kj_ok2 (kj_hlen name) (kj_good name)
    kj_hT (envRel_cap1 hb) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.kj_compile_noovf
