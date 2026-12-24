/-
  row 1048 S2: the reds for Brownfield/GreenCjJ2.lean (PREDICTIONS-CJSON-S2, SK5: KR1 to KR4), written after it was green and before this file is built. Each `example` must be REFUSED, with one error.
-/
import Brownfield.GreenCjJ2

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (Md)

variable {p : Int} {s out : List Nat} (hT : Text s)

-- KR1: a star with a dot behind it does not end the comment.
example {t : List Nat} (h : At p s out 3 .top t) : At p s out 23 .block (42 :: 46 :: t) :=
  block_end hT h

-- KR2: a newline is not passed inside the comment.
example {t : List Nat} (h : At p s out 15 .line t) : At p s out 15 .line (10 :: t) :=
  line_step hT (by decide) h

-- KR3: a backslash in a string is not a plain byte.
example {t : List Nat} (h : At p s out 32 .str t) : At p s out 32 .str (92 :: t) :=
  str_step hT (by decide) (by decide) h

-- KR4: the escape needs the byte behind the backslash in the buffer (here the read index may be the last cell).
example (L : Nat) (Q : Atom₂ → Assn) (w j : Int) (b1 b2 b3 b4 : Bool) (g : Int → Int) (hw0 : 0 ≤ w) (hwj : w ≤ j) (hjL : j < (L : Int))
    (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (hb' : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255) (h92 : g (p + j) = 92)
    (H : ∀ b1 b2 b3 b4, TC p L Q 32 (w + 1 + 1) (j + 1 + 1) b1 b2 b3 b4
      (Function.update (Function.update g (p + w) (low (g (p + j)))) (p + (w + 1)) (low (g (p + (j + 1)))))) : TC p L Q 32 w j b1 b2 b3 b4 g :=
  strEscB p L Q w j b1 b2 b3 b4 g hw0 hwj (by omega) hb hb' h92 H

end Brownfield.CJV
