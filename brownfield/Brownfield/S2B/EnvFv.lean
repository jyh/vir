/-
  STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS FS4): three of S2B
  `compile_refines_noovf`'s four semantic premises for the writer's typed instance, as this row's EnvKv
  (tools/mk_cares_encode_fixed_s2.py). `EnvRel` is TWO `VRel.cap`s, by EnvCv's generic `envRel_cap2` (imported, not copied;
  name's cap first, Γ₀'s order); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis
  here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsFv

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **fv_compile_noovf.** the writer's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory:
    every returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at
    `bits 32`. The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (name's first); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem fv_compile_noovf (name q0 : Int) (Ln Lq : Nat) (σ : Store)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup name = some Ln) (hq : σ.R.lookup q0 = some Lq)
    (hsrc : SrcInRange (instL 0 [.const (.cap name), .const (.cap q0)] eTyE, σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyE, σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γe eTyE []).2 n
          (.run (lower2T Γe eTyE []).1 [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γe eTyE []).2 scaleLay σ' fvTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γe [true, true] eTyE fvTr [.const (.cap name), .const (.cap q0)] _
    fv_typedB fv_wfB fv_fnOk fv_ok2 (fv_hlen name q0) (fv_good name q0)
    fv_hT (envRel_cap2 hb hq) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.fv_compile_noovf
