/-
  row 1052: the reds for Brownfield/GreenCjF.lean (PREDICTIONS-CJSON-DOMAIN, CD4 and CD5: KD1 to KD4), written before this file is built. Each must be REFUSED, with one error.
-/
import Brownfield.GreenCjF

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (minify)

-- KD1: `/*/` is a closed comment for this function, so no fault is claimed there.
example (σ : Store) (hσ : RegionAt 0 4 (bufAt 0 [47, 42, 47, 0]) σ) : ∃ c, Steps₂ (eCl 0, σ) c ∧ Faults c :=
  cj_faults 0 [47, 42, 47] (by unfold Text; decide) (by decide +kernel) σ hσ

-- KD2: the NUL's own cell is in the buffer: the outer loop's test may read it.
example {p : Int} {Q : Atom₂ → Assn} {w : Int} {b1 b2 b3 b4 : Bool} {g : Int → Int} : TC.flt p 3 Q 3 w 2 b1 b2 b3 b4 g :=
  out3 (by omega)

-- KD3: block 48 returns, and a return is no fault.
faultise c48

-- KD4: in a buffer one cell longer than the text needs, nothing is said.
example (p : Int) (s : List Nat) (hT : Text s) (σ : Store) (hσ : RegionAt p (s.length + 2) (bufAt p (s ++ [0])) σ) :
    (∀ c, Steps₂ (eCl p, σ) c → ¬ Faults c) ↔ minify s ≠ none :=
  cj_safe_iff p s hT σ hσ

end Brownfield.CJV
