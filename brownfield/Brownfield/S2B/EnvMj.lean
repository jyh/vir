/-
  [row 745 m2 stages 1-3, PREDICTIONS-HARDENED-MJ-1: DERIVED from EnvMv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 600 stage 2 (PREDICTIONS-M2-STATICS MS2): three of S2B `compile_refines_noovf`'s four semantic premises for m2's
  typed instance, as D6's EnvUv. `EnvRel` is two `VRel.cap`s by the generic `envRel_cap2` (from's cap first, Γ₀'s order); `Layout`
  and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsMj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **mj_compile_noovf.** m2's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning ⟶₂
    run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `prod tbool tint` (the
    pointer). The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (from's cap fr first); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem mj_compile_noovf (size fr ua : Int) (Lf Lu : Nat) (σ : Store) (hsz : inRange size = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hf : σ.R.lookup fr = some Lf) (hu : σ.R.lookup ua = some Lu)
    (hsrc : SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyMj size), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyMj size), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γmj (eTyMj size) []).2 n
          (.run (lower2T Γmj (eTyMj size) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γmj (eTyMj size) []).2 scaleLay σ' mjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γmj [true, true] (eTyMj size) mjTr [.const (.cap fr), .const (.cap ua)] _
    (mj_typedB size) (mj_wfB size) (mj_fnOk size) (mj_ok2 size hsz) (mj_hlen fr ua) (mj_good fr ua)
    (mj_hT size) (envRel_cap2 hf hu) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.mj_compile_noovf
