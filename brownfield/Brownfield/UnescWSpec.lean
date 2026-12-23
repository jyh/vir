/-
  STATUS-vir row 823 S1b (PREDICTIONS-UNESC-W-S1B): the SPEC of sudo set_cmnd's W twin (1.9.5p2, the fix), on D6's
  definitions (GreenUnescV1's `unesc`, `bsR`; GreenUnescD6V2's `joinS`): what C computes over the arguments NewArgv names.
  - `argW`: argument t's bytes, s1's for tag 1 and s2's for tag 2, up to (not including) that string's least zero (z1, z2);
  - `joinW`: each argument's unescape followed by one space, in NewArgv's order (D6's `joinS`, one argument per TAG rather than
    one per packed segment); the fixed release's heap holds `(joinW …).dropLast ++ [0]` and it returns `(true, 0)`;
  - `sizeW`: the heap size the sizing loop asks, Σ (strlen + 1) over the arguments (heapcap's contract: call is that size);
  - `TagsW`: NewArgv holds the TAGS: cell 0 unread, cells 1..m the tags (each 1 or 2), cell m + 1 zero.
  Checked against the NATIVE binary's outputs in UnescWSpecCheck.lean (generated from object-SUDO/w.native.txt).
  DECLARED: under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so the
  program is not byte-for-byte sudo's caller.
-/
import Brownfield.GreenUnescV1

namespace Brownfield.WV
open Brownfield.SU (unesc bsR)

/-- Argument t's bytes: s1's for tag 1, s2's otherwise (tag 2 under `TagsW`), up to that string's least zero. -/
def argW (s1 s2 : Int) (f1 f2 : Int → Int) (z1 z2 : Int) (t : Int) : List Nat :=
  if t = 1 then bsR s1 f1 z1 0 else bsR s2 f2 z2 0

/-- S: each argument's unescape followed by one space, in NewArgv's order. -/
def joinW (s1 s2 : Int) (f1 f2 : Int → Int) (z1 z2 : Int) : List Int → List Nat
  | [] => []
  | t :: ts => unesc (argW s1 s2 f1 f2 z1 z2 t) ++ (32 :: joinW s1 s2 f1 f2 z1 z2 ts)

/-- The heap size the sizing loop asks: Σ (strlen + 1) over the arguments. -/
def sizeW (z1 z2 : Int) : List Int → Int
  | [] => 0
  | t :: ts => (if t = 1 then z1 else z2) + 1 + sizeW z1 z2 ts

/-- NewArgv holds the TAGS: cells 1..m the tags (each 1 or 2), cell m + 1 zero; cell 0 is never read. -/
def TagsW (NewArgv : Int) (La : Nat) (fa : Int → Int) (ts : List Int) : Prop :=
  ts.length + 2 ≤ La ∧ (∀ i : Nat, i < ts.length → fa (NewArgv + 1 + i) = ts.getD i 0) ∧
    fa (NewArgv + 1 + ts.length) = 0 ∧ ∀ t ∈ ts, t = 1 ∨ t = 2

end Brownfield.WV
