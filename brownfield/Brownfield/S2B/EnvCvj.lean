/-
  [row 750 crc32 stages 1-3, PREDICTIONS-HARDENED-CJ-1: DERIVED from EnvCv.lean by token renames (tools/mk_crc32_cvj_s123.py) for the HARDENED (`--cap-var --poison-join`) term; then by hand: EnvCv's generic `envRel_cap2` imported, not redeclared]
  STATUS-vir row 573 stage 1 (PREDICTIONS-S2B-ENV): three of S2B `compile_refines_noovf`'s four semantic premises for crc32_z's
  typed instance. `EnvRel` is two `VRel.cap`s; `Layout` and `MemRel` are K5's generic loader, ported (LoaderB). `SrcInRange` stays
  a hypothesis here (SURVEY-S2B-SEMANTIC §3, a later stage).
-/
import Brownfield.S2B.NoOvfSrcT
import Brownfield.S2B.StaticsCvj
import Brownfield.S2B.EnvCv
import Brownfield.S2B.LoaderB

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.LoaderB

/-- **cvj_compile_noovf.** crc32_z's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result. The type and static
    premises are rows 570–571's; `EnvRel` is EnvCv's generic `envRel_cap2` (imported, not copied; table cap g first, Γ₀'s order); `Layout`/`MemRel` are `loader_ok`'s.
    Open here: `hsrc`. -/
theorem cvj_compile_noovf (crc len g b : Int) (Lb : Nat) (σ : Store) (hcrc : inRange crc = true) (hlen : inRange len = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hg : σ.R.lookup g = some 256) (hb : σ.R.lookup b = some Lb)
    (hsrc : SrcInRange (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γcj (eTyj crc len) []).2 k
          (.run (lower2T Γcj (eTyj crc len) []).1 [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γcj (eTyj crc len) []).2 scaleLay σ' cvjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γcj [true, true] (eTyj crc len) cvjTr [.const (.cap g), .const (.cap b)] _
    (cvj_typedB crc len) (cvj_wfB crc len) (cvj_fnOk crc len) (cvj_ok2 crc len hcrc hlen) (cvj_hlen g b) (cvj_good g b)
    (cvj_hT crc len) (envRel_cap2 hg hb) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.cvj_compile_noovf
