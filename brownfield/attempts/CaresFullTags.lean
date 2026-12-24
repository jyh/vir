/-
  row 1097, the non-author read of row 1095 and of row 1096's corrections. Two questions, one run. Nothing imports this file.
  - `wv_tags_needed`: is the list of tags in `wv_rises` the shortest one? With any one of the 32 taken out the reading of the writer says no, for some call hands that tag on.
    A list that is too short is refused, then, and not passed over: this is the red that row 1095 had for a tag too many (0) and not for one too few.
  - Lean's own `parseImports` on three spellings of two imports: `import` with a comment, or with a name in guillemets, right behind the word, which tools/olean_twice.py did not read and did not refuse; and a comment whose first character is a slash, which it refused.
  Predicted: `saltbuild EXIT=0`; `wv_tags_needed` on propext alone; both imports read in all three, no message.
-/
import Lean
import Brownfield.S2B.CaresFull

namespace Brownfield.S2BXF.R1097
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield
open Brownfield.RIS (Sh ckP)
open Brownfield.S2BXF (wvS wvTags)

set_option maxRecDepth 200000 in
theorem wv_tags_needed : (wvTags.all fun t => !ckP (wvTags.filter fun u => !decide (u = t)) wvS [.clean, .ptr] (lowerT eTyW)) = true := by
  rw [lift_tyW]
  by_kernel

end Brownfield.S2BXF.R1097

#print axioms Brownfield.S2BXF.R1097.wv_tags_needed

def spelt1097 : List String := ["import A.B\nimport-- c\nC.D\n", "import A.B\nimport«C».D\n", "/-/- a -/\nimport A.B\nimport C.D\n"]

#eval show IO Unit from do
  for s in spelt1097 do
    let (is, _, ms) ← Lean.Elab.parseImports s
    let got := (is.map (·.module)).filter (· != `Init)
    IO.println s!"READ1097 spelt: {got} errors {ms.hasErrors}"
    unless got == #[`A.B, `C.D] && !ms.hasErrors do throw (IO.userError "not read as two imports")
