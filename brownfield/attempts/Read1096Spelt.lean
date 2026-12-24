/-
  row 1096: the four spellings of two imports that selftest T9 of tools/olean_twice.py has, read by Lean's own `parseImports`: the second half of Read1096Pairs.lean, which named that function without its namespace.
  The first half of that file ran (logs/bf-1463.log): of 48 pairs of modules Lean refuses the 36 that the tool refuses, each with the module and the name that the tool gives first, and takes the 12 others.
  DO NOT RUN Read1096Pairs.lean AGAIN AS IT IS: the environments of its 48 imports are not given back, and the run came to a footprint of 58 GB. A few pairs for each run are enough.
  Predicted: `saltbuild EXIT=0`, both imports read in all four, no message.
-/
import Lean

open Lean

def spelt : List String := ["import A.B\nimport  C.D\n", "import A.B import C.D\n", "import A.B\n  import C.D\n", "-- /- \n/- a /- b -/ -/ import A.B -- c\n/- d -/ import\nC.D\n"]

#eval show IO Unit from do
  for s in spelt do
    let (is, _, ms) ← Lean.Elab.parseImports s
    let got := (is.map (·.module)).filter (· != `Init)
    IO.println s!"READ1096 spelt: {got} errors {ms.hasErrors}"
    unless got == #[`A.B, `C.D] && !ms.hasErrors do throw (IO.userError "not read as two imports")
