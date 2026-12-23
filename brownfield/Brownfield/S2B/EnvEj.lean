/-
  [row 738 1.11.0-writer stages 1+2, PREDICTIONS-HARDENED-EJ-3: DERIVED from EnvEv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer]
  STATUS-vir row 722 cares_encode stage 2 (PREDICTIONS-CARES-ENCODE-STATICS WS4): three of S2B `compile_refines_noovf`'s four
  semantic premises for the 1.11.0 writer's typed instance, as this row's EnvFv (tools/mk_cares_encode_s2.py). `EnvRel` is TWO
  `VRel.cap`s, by EnvCv's generic `envRel_cap2` (imported, not copied; name's cap first, Γ₀'s order); `Layout` and `MemRel` are
  the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsEj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **wj_compile_noovf.** the 1.11.0 writer's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory:
    every returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at
    `bits 32`. The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (name's first); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem wj_compile_noovf (name q0 : Int) (Ln Lq : Nat) (σ : Store)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup name = some Ln) (hq : σ.R.lookup q0 = some Lq)
    (hsrc : SrcInRange (instL 0 [.const (.cap name), .const (.cap q0)] eTyWj, σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyWj, σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γwj eTyWj []).2 n
          (.run (lower2T Γwj eTyWj []).1 [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γwj eTyWj []).2 scaleLay σ' wjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γwj [true, true] eTyWj wjTr [.const (.cap name), .const (.cap q0)] _
    wj_typedB wj_wfB wj_fnOk wj_ok2 (wj_hlen name q0) (wj_good name q0)
    wj_hT (envRel_cap2 hb hq) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.wj_compile_noovf
