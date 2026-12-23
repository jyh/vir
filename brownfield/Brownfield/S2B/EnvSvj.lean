/-
  [row 746 strlcpy stages 1-3, PREDICTIONS-HARDENED-LJ-1: DERIVED from EnvSv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) term]
  STATUS-vir row 585 stage 2 (PREDICTIONS-STRLCPY-STATICS SS6): three of S2B `compile_refines_noovf`'s four semantic premises for
  strlcpy's typed instance, as crc32's EnvCv. `EnvRel` is two `VRel.cap`s by the generic `envRel_cap2` (src's cap first, Γ₀'s
  order); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsSvj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **svj_compile_noovf.** strlcpy's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result. The type and static
    premises are stages 1–2's; `EnvRel` is `envRel_cap2` (src's cap s first); `Layout`/`MemRel` are `loader_ok`'s. Open: `hsrc`. -/
theorem svj_compile_noovf (dsize s d : Int) (Ls Ld : Nat) (σ : Store) (hds : inRange dsize = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hs : σ.R.lookup s = some Ls) (hd : σ.R.lookup d = some Ld)
    (hsrc : SrcInRange (instL 0 [.const (.cap s), .const (.cap d)] (eTySj dsize), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap s), .const (.cap d)] (eTySj dsize), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γsj (eTySj dsize) []).2 k
          (.run (lower2T Γsj (eTySj dsize) []).1 [scaleLay s, BitVec.ofNat 64 Ls, scaleLay d, BitVec.ofNat 64 Ld] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γsj (eTySj dsize) []).2 scaleLay σ' svjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γsj [true, true] (eTySj dsize) svjTr [.const (.cap s), .const (.cap d)] _
    (svj_typedB dsize) (svj_wfB dsize) (svj_fnOk dsize) (svj_ok2 dsize hds) (svj_hlen s d) (svj_good s d)
    (svj_hT dsize) (envRel_cap2 hs hd) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.svj_compile_noovf
