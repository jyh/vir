/-
  STATUS-vir row 1012, after bf-1264 (ZX2 and ZX3 red: the kernel's list is not the script's). Print the lists the checker gives for
  the two controls' tables, at dsize 7 (the printer's), built from svTZ by the same change the generator makes (every label's src base
  word 9 -> 7; every label's dst words 7, 8 -> 9, 10), and the entry words of label 3 under each.
-/
import Brownfield.S2B.X86SvStepsZ

namespace Brownfield.P1012Z
open VIRC Brownfield.S2BX Brownfield.NSZ

def t2 : List EntZ := svTZ.map fun e => { e with pb := 7 }
def t3 : List EntZ := svTZ.map fun e => { e with pdb := 9, pdl := 10 }

def kinds (l : List AVZ) : List String := l.map fun
  | .top => "top" | .con _ => "con" | .lin _ => "lin" | .rng _ _ _ => "rng" | .idx _ => "idx" | .len => "len" | .base => "base"
  | .dbase => "dbase" | .dlen => "dlen" | .cz => "cz" | .zw => "zw" | .zt _ => "zt"

end Brownfield.P1012Z

open Brownfield.P1012Z Brownfield.S2BX Brownfield.NSZ in
#eval IO.println s!"ZX2 refused {refusedZ ⟨1, 0, 12, t2, true, true, true⟩ (svWBody 7) t2 0}; ZX3 refused {refusedZ ⟨1, 0, 12, t3, true, true, true⟩ (svWBody 7) t3 0}; the table itself {refusedZ svPZ (svWBody 7) svTZ 0}"

open Brownfield.P1012Z Brownfield.S2BX Brownfield.NSZ in
#eval IO.println s!"label 3 entry, ZX2: {match t2[3]? with | some e => kinds (entryZ ⟨1, 0, 12, t2, true, true, true⟩ 3 e) | none => []}; ZX3: {match t3[3]? with | some e => kinds (entryZ ⟨1, 0, 12, t3, true, true, true⟩ 3 e) | none => []}"
