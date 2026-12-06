/-
  [row 748 adler stages 1-3, PREDICTIONS-HARDENED-AJ-1: DERIVED from EnvAv.lean by token renames for the HARDENED (`--cap-var --poison-join`) term; then by hand: EnvAv's generic `envRel_cap1` imported, not redeclared]
  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS4): three of S2B `compile_refines_noovf`'s four semantic premises for
  adler32_z's typed instance, as row 586's EnvUv (tools/mk_s2_av.py). `EnvRel` is ONE `VRel.cap`, by EnvAv's generic `envRel_cap1` (imported, not copied);
  `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvAv
import Brownfield.S2B.StaticsAvj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **avj_compile_noovf.** adler32_z's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every
    returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `bits 64`.
    The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap1` (buf's cap b); `Layout`/`MemRel` are `loader_ok`'s.
    Open: `hsrc`. -/
theorem avj_compile_noovf (adler len b : Int) (Lb : Nat) (σ : Store) (ha : inRange adler = true) (hl : inRange len = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup b = some Lb)
    (hsrc : SrcInRange (instL 0 [.const (.cap b)] (eTyAj adler len), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap b)] (eTyAj adler len), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γaj (eTyAj adler len) []).2 n
          (.run (lower2T Γaj (eTyAj adler len) []).1 [scaleLay b, BitVec.ofNat 64 Lb] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γaj (eTyAj adler len) []).2 scaleLay σ' avjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γaj [true] (eTyAj adler len) avjTr [.const (.cap b)] _
    (avj_typedB adler len) (avj_wfB adler len) (avj_fnOk adler len) (avj_ok2 adler len ha hl) (avj_hlen b) (avj_good b)
    (avj_hT adler len) (envRel_cap1 hb) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.avj_compile_noovf
