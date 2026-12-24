/-
  row 1049 S4: the reds for Brownfield/GreenCjJ4.lean (PREDICTIONS-CJSON-S4, CF5: KF1 to KF5), written before this file is built. Each `example` must be REFUSED, with one error.
-/
import Brownfield.GreenCjJ4

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (minify region)
open Brownfield.TH (TripleH)

-- KF1: a NUL inside the text: the C stops there, and the SPEC does not. `Text s` cannot be shown.
example : Triple (RegionAt 0 3 (bufAt 0 [0, 32, 0])) (eCl 0) (PostC 0 [0, 32] [0]) :=
  cj_claim 0 [0, 32] [0] (by unfold Text; decide) (by decide +kernel)

-- KF2: the cells behind the new NUL are the old ones, not cleared.
example : ∃ a σ', Steps₂ (eCl 0, CJR.wst1 CJW.jsonD3) (.ret a, σ') ∧ RegionAt 0 10 (bufAt 0 [123, 34, 97, 34, 58, 49, 125, 0, 0, 0]) σ' :=
  cj_D3

-- KF3: a string that is not closed has no answer in the SPEC.
example : Triple (RegionAt 0 3 (bufAt 0 [34, 97, 0])) (eCl 0) (PostC 0 [34, 97] [34, 97]) :=
  cj_claim 0 [34, 97] [34, 97] (by unfold Text; decide) (by decide +kernel)

-- KF4: nor has the string of CVE-2019-11834, and so the total form says nothing there.
example : TripleH (RegionAt 0 3 (bufAt 0 [34, 92, 0])) (eCl 0) (PostC 0 CJW.sD1 CJW.sD1) :=
  cj_total 0 CJW.sD1 CJW.sD1 (by unfold Text; decide) (by decide +kernel)

-- KF5: the claim alone does not say that the term returns.
example (p : Int) (s out : List Nat) (hT : Text s) (hm : minify s = some out) : TripleH (RegionAt p (s.length + 1) (bufAt p (s ++ [0]))) (eCl p) (PostC p s out) :=
  cj_claim p s out hT hm

end Brownfield.CJV
