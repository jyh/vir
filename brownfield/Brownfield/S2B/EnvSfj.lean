/-
  [row 743 stages 1+2, PREDICTIONS-HARDENED-SJ-1: DERIVED from EnvSf.lean by ordered renames for the HARDENED (`--movechk --poison-join --movechk-formed`) sum_copy; no proof edit]
  STATUS-vir row 594 stage 2 (PREDICTIONS-SUMCOPY-STATICS SF4): three of S2B `compile_refines_noovf`'s four semantic premises for
  sum_copy's typed frame-cap instance, as strlcpy's EnvSv. `EnvRel` is two `VRel.cap`s by the generic `envRel_cap2` (the frame's cap
  first, Γ₀'s order); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
  The frame is a region of length 16 (the array's), and nothing is assumed of its contents.
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsSfj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **sfj_compile_noovf.** sum_copy's S2B instance over its frame, compiled by S1∘S2 against the scaled loader's layout and memory:
    every returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result. The type and
    static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (the frame pb first); `Layout`/`MemRel` are `loader_ok`'s.
    Open: `hsrc`. -/
theorem sfj_compile_noovf (n pb p : Int) (L : Nat) (σ : Store) (hn : inRange n = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup pb = some 16) (hs : σ.R.lookup p = some L)
    (hsrc : SrcInRange (instL 0 [.const (.cap pb), .const (.cap p)] (eTySfj n), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap pb), .const (.cap p)] (eTySfj n), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γsfj (eTySfj n) []).2 k
          (.run (lower2T Γsfj (eTySfj n) []).1 [scaleLay pb, BitVec.ofNat 64 16, scaleLay p, BitVec.ofNat 64 L] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γsfj (eTySfj n) []).2 scaleLay σ' sfjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γsfj [true, true] (eTySfj n) sfjTr [.const (.cap pb), .const (.cap p)] _
    (sfj_typedB n) (sfj_wfB n) (sfj_fnOk n) (sfj_ok2 n hn) (sfj_hlen pb p) (sfj_good pb p)
    (sfj_hT n) (envRel_cap2 hb hs) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.sfj_compile_noovf
