/- STATUS-vir row 591 (PREDICTIONS-STMT-RENAME SR3): the reds. Expected: EXIT=1 with exactly FIVE errors, one at each
  `#stmt_rename` line below and none elsewhere: the four pairs under `norename` (the rename is not vacuous) and the plant (one
  change: `len ≤ L` → `len < L`). -/
import Brownfield.StmtRename
import Brownfield.GreenAdlerV4
import Brownfield.GreenAdlerV4MC

namespace Brownfield.MC
open VIRC VIRL1 VIRL2

/-- adler_safe's statement with ONE change, its last hypothesis `len ≤ L` → `len < L`. -/
def plantLt : Prop := ∀ (adler b len : Int) (L : Nat) (f : Int → Int) (hlen : 0 ≤ len ∧ len < 2 ^ 64) (hL : len < L),
    Triple (RegionAt b L f) (eAdler adler b len) (PostA b L f)

end Brownfield.MC

#stmt_rename Brownfield.adler_safe Brownfield.MC.adler_safe Brownfield.MC Brownfield norename
#stmt_rename Brownfield.adler_value1 Brownfield.MC.adler_value1 Brownfield.MC Brownfield norename
#stmt_rename Brownfield.adler_value_short Brownfield.MC.adler_value_short Brownfield.MC Brownfield norename
#stmt_rename Brownfield.adler_value Brownfield.MC.adler_value Brownfield.MC Brownfield norename
#stmt_rename Brownfield.adler_safe Brownfield.MC.plantLt Brownfield.MC Brownfield
