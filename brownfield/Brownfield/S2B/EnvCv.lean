/-
  STATUS-vir row 573 stage 1 (PREDICTIONS-S2B-ENV): three of S2B `compile_refines_noovf`'s four semantic premises for crc32_z's
  typed instance. `EnvRel` is two `VRel.cap`s; `Layout` and `MemRel` are K5's generic loader, ported (LoaderB). `SrcInRange` stays
  a hypothesis here (SURVEY-S2B-SEMANTIC §3, a later stage).
-/
import Brownfield.S2B.NoOvfSrcT
import Brownfield.S2B.StaticsCv
import Brownfield.S2B.LoaderB

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.LoaderB

/-- EnvRel for two cap parameters, at ANY table and layout (generic: names no program). -/
theorem envRel_cap2 {T : Table} {lay : Int → W} {σ : Store} {p q : Int} {n m : Nat}
    (hp : σ.R.lookup p = some n) (hq : σ.R.lookup q = some m) :
    VIRC.B.EnvRel T lay σ [tcap, tcap] ([(Atom.const (.cap p) : Atom₂), .const (.cap q)].map valOf)
      [lay p, BitVec.ofNat 64 n, lay q, BitVec.ofNat 64 m] := by
  have h := VIRC.B.EnvRel.cons (T := T) (lay := lay) (VIRC.B.VRel.cap (T := T) (lay := lay) hp)
    (VIRC.B.EnvRel.cons (VIRC.B.VRel.cap (T := T) (lay := lay) hq) .nil)
  simpa [valOf, tcap] using h

/-- **cv_compile_noovf.** crc32_z's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result. The type and static
    premises are rows 570–571's; `EnvRel` is `envRel_cap2` (table cap g first, Γ₀'s order); `Layout`/`MemRel` are `loader_ok`'s.
    Open here: `hsrc`. -/
theorem cv_compile_noovf (crc len g b : Int) (Lb : Nat) (σ : Store) (hcrc : inRange crc = true) (hlen : inRange len = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hg : σ.R.lookup g = some 256) (hb : σ.R.lookup b = some Lb)
    (hsrc : SrcInRange (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γc (eTy crc len) []).2 k
          (.run (lower2T Γc (eTy crc len) []).1 [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γc (eTy crc len) []).2 scaleLay σ' cvTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γc [true, true] (eTy crc len) cvTr [.const (.cap g), .const (.cap b)] _
    (cv_typedB crc len) (cv_wfB crc len) (cv_fnOk crc len) (cv_ok2 crc len hcrc hlen) (cv_hlen g b) (cv_good g b)
    (cv_hT crc len) (envRel_cap2 hg hb) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.envRel_cap2
#print axioms Brownfield.S2BE.cv_compile_noovf
