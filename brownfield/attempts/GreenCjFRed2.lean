/-
  row 1057: the reds for `cj_reads_behind` (PREDICTIONS-CJSON-BEHIND, BH5: BK1 to BK3), written before Brownfield/GreenCjF.lean is built with it. Each must be REFUSED, with one error.
-/
import Brownfield.GreenCjF

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (minify)

-- BK1: at index |s|, the NUL's own cell, which is in the buffer.
example (p : Int) (s : List Nat) (hT : Text s) (hn : minify s = none) (σ : Store) (hσ : RegionAt p (s.length + 1) (bufAt p (s ++ [0])) σ) :
    ∃ as τ e σ' g, Steps₂ (eCl p, σ) (.letOp .load as τ e, σ') ∧ Atom.evalL as = some [.const (.cap p), .const (.int (s.length : Int))] ∧ RegionAt p (s.length + 1) g σ' :=
  cj_reads_behind p s hT hn σ hσ

-- BK2: `/*/` is a closed comment for this function.
example (σ : Store) (hσ : RegionAt 0 4 (bufAt 0 [47, 42, 47, 0]) σ) :
    ∃ as τ e σ' g, Steps₂ (eCl 0, σ) (.letOp .load as τ e, σ') ∧ Atom.evalL as = some [.const (.cap 0), .const (.int 4)] ∧ RegionAt 0 4 g σ' :=
  cj_reads_behind 0 [47, 42, 47] (by unfold Text; decide) (by decide +kernel) σ hσ

-- BK3: the outer door at an index two behind the buffer: the load is refused there too, but it is not the first cell behind.
example {p w : Int} {b1 b2 b3 b4 : Bool} {g : Int → Int} : TC.flt p 3 (Behind p 3) 3 w 4 b1 b2 b3 b4 g :=
  out3 (by omega)

end Brownfield.CJV
