/-
  STATUS-vir row 1010, arm C: `gl` through a checked add or subtraction of 0 (dn_expand's label 7 tests
  `slt (sext.p32_64 I) (ofInt.w64 (L + 0))`, the + 0 a checked integer op of the dispatcher, the printer's `w7*`, bf-1238).
  As GKProbe's loop (copied below), with L wrapped: GI `L + 0` accepted; GK `L - 0` accepted; GJ `L + 1` refused.
  PREDICTED for its first build, against StepsCheckG at 18dcafd6 (arithG has no `gl` rule): 2 errors, GI and GK; GJ holds.
  PREDICTED after `arithG` carries `gl` through ± 0: 0 errors.
-/
import Brownfield.StepsCheckG

open Brownfield.NSG Brownfield.NS2 Brownfield.NS VIRC

/-- GKProbe's gLoop with the bound read through `arith op L c`. -/
def gLoopA (op : AOp) (c : W) : WCode :=
  .mop (.sext .p32_64) [.slice 1 1] <|
  .mop (.ofInt .w64) [.arith op (.slice 3 1) (.imm [c])] <|
  .mop (.cmp .slt .w64) [.slice 1 1, .slice 0 1] <|
  .ite (.slice 0 1)
    (.mop (.chk .addNsw .w32) [.slice 4 1, .imm [1]] <|
      .app (.slice 9 1) (.cat (.slice 4 1) (.cat (.slice 0 1) (.slice 6 3))))
    (.ret (.imm [0]))

def gBoxA : Box := ⟨0, 2 ^ 64, 0, 2 ^ 64⟩
def eLoopA : EntG := ⟨1, 2, 3, 4, false, 10000, 10000, 0, gBoxA⟩
def gPA (T : List EntG) : ParG := ⟨1, 0, 5, T, true⟩
def refA (body : WCode) : List Nat := refusedG (gPA [eLoopA]) body [eLoopA] 0

/-- GI: L + 0. -/
example : refA (gLoopA .add 0) = [] := by decide +kernel
/-- GK: L - 0. -/
example : refA (gLoopA .sub 0) = [] := by decide +kernel
/-- GJ: L + 1, refused. -/
example : refA (gLoopA .add 1) = [0] := by decide +kernel
