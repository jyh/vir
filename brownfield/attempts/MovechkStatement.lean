/- STATUS-vir row 536, PREDICTIONS-T-MOVECHK MC7/MC9: the ported statements beside the old ones, fully qualified, for a textual
  comparison up to `Brownfield.MC.` -> `Brownfield.` and `tl_adler_mc` -> `tl_adler`. -/
import Brownfield.GreenAdlerV4
import Brownfield.GreenAdlerV4MC

set_option pp.fullNames true

#check @Brownfield.adler_safe
#check @Brownfield.MC.adler_safe
#check @Brownfield.adler_value1
#check @Brownfield.MC.adler_value1
#check @Brownfield.adler_value_short
#check @Brownfield.MC.adler_value_short
#check @Brownfield.adler_value
#check @Brownfield.MC.adler_value
