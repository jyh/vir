/-
  row 1058: the red for `cj_fault_is_behind` (PREDICTIONS-CJSON-BEHIND, Addendum 2, BK4), written before Brownfield/GreenCjF.lean is built with it. It must be REFUSED, with one error.
-/
import Brownfield.GreenCjF

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (minify)

-- BK4: at index |s| + 2, where the C itself reads after an open comment. The term does not come that far.
example (p : Int) (s : List Nat) (hT : Text s) (hn : minify s = none) (σ : Store) (hσ : RegionAt p (s.length + 1) (bufAt p (s ++ [0])) σ)
    (c : Config) (hs : Steps₂ (eCl p, σ) c) (hc : Faults c) :
    ∃ as τ e σ' g, c = (.letOp .load as τ e, σ') ∧ Atom.evalL as = some [.const (.cap p), .const (.int ((s.length : Int) + 2))] ∧ RegionAt p (s.length + 1) g σ' :=
  cj_fault_is_behind p s hT hn σ hσ c hs hc

end Brownfield.CJV
