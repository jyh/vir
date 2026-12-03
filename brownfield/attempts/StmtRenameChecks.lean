/- STATUS-vir row 591 (PREDICTIONS-STMT-RENAME SR1, SR2): the four ported adler statements against the old ones at the Expr level,
  and the planted control's twin. Expected: EXIT=0, five STMT-RENAME IDENTICAL info lines, no error. -/
import Brownfield.StmtRename
import Brownfield.GreenAdlerV4
import Brownfield.GreenAdlerV4MC

namespace Brownfield.MC
open VIRC VIRL1 VIRL2

/-- adler_safe's statement, typed again from GreenAdlerMC.lean:276-277 (SR2: it must read IDENTICAL, so the plant in the reds file
  fails for its one change and not for a typing difference). -/
def plantSame : Prop := ∀ (adler b len : Int) (L : Nat) (f : Int → Int) (hlen : 0 ≤ len ∧ len < 2 ^ 64) (hL : len ≤ L),
    Triple (RegionAt b L f) (eAdler adler b len) (PostA b L f)

end Brownfield.MC

#stmt_rename Brownfield.adler_safe Brownfield.MC.adler_safe Brownfield.MC Brownfield
#stmt_rename Brownfield.adler_value1 Brownfield.MC.adler_value1 Brownfield.MC Brownfield
#stmt_rename Brownfield.adler_value_short Brownfield.MC.adler_value_short Brownfield.MC Brownfield
#stmt_rename Brownfield.adler_value Brownfield.MC.adler_value Brownfield.MC Brownfield
#stmt_rename Brownfield.adler_safe Brownfield.MC.plantSame Brownfield.MC Brownfield
