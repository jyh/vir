/-
  row 1061: XR2 of attempts/SudoP1ExactRed.lean again. There it was refused for a metavariable in its `by decide` and not for what it says. Here the byte is named, and the same claim is put to one closed input. Each must be REFUSED, with one error.
-/
import Brownfield.SudoP1Spec

namespace Brownfield.SP1

-- XR2a: an escaped NUL that ends its argument.
example (r : List Nat) (k : Nat) : p1Out (92 :: 0 :: r) (k + 1) = (p1Out r k).map (fun s => 0 :: 32 :: s) :=
  p1Out_esc (c := 0) (by decide) r k

-- XR2b: the same at `\` NUL `x` NUL, k = 2: that spec has the text NUL, space, `x`, space there.
example : p1Out [92, 0, 120, 0] 2 = some [0, 32, 120, 32] := by
  decide

end Brownfield.SP1
