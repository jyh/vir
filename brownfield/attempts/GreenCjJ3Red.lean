/-
  row 1049 S3: the reds for Brownfield/GreenCjJ3.lean (PREDICTIONS-CJSON-S3, CL5: KS1 to KS4), written before this file is built. Each `example` must be REFUSED, with one error.
-/
import Brownfield.GreenCjJ3

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (Md)

variable {p : Int} {s out : List Nat} (hT : Text s)

-- KS1: a vertical tab is not white space for this function.
example {t : List Nat} (h : At p s out 3 .top t) : At p s out 3 .top (11 :: t) :=
  top_white hT (by decide) h

-- KS2: a slash with a slash behind it is not a plain byte.
example (h : At p s out 3 .top [47]) : At p s out 3 .top [47, 47] :=
  top_plain hT (by decide) (by decide) (by decide) (by decide) h

-- KS3: behind a quote the text is read in the string's mode, not in the top's.
example {t : List Nat} (h : At p s out 3 .top t) : At p s out 3 .top (34 :: t) :=
  top_quote hT h

-- KS4: block 13 asks for a slash, not for a star.
example {L : Nat} {Q : Atom₂ → Assn} {w j : Int} {b1 b2 b3 b4 : Bool} {g : Int → Int} (hj0 : 0 ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (HY : g (p + (j + 1)) = 42 → TC p L Q 14 w j b1 b2 b3 b4 g) (HN : g (p + (j + 1)) ≠ 47 → TC p L Q 20 w j b1 b2 b3 b4 g) : TC p L Q 13 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 13 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (HY ((e42 hb).1 (of_decide_eq_true hc))) rfl rfl
  · exact jC (HN fun h => absurd ((e47 hb).2 h) (of_decide_eq_false hc)) rfl rfl

end Brownfield.CJV
