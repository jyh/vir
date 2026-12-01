# row 536 (PREDICTIONS-T-MOVECHK, the port): GreenAdler and GreenAdlerV1-V4 onto TL_adler_mc, by this map and nothing else.
# usage: sed -f tools/movechk_port.sed Brownfield/GreenAdler.lean > Brownfield/GreenAdlerMC.lean   (and V1-V4 likewise)
s/^import Brownfield\.TL_adler$/import Brownfield.TL_adler_mc/
s/^import Brownfield\.GreenAdler$/import Brownfield.GreenAdlerMC/
s/^import Brownfield\.GreenAdlerV1$/import Brownfield.GreenAdlerV1MC/
s/^import Brownfield\.GreenAdlerV2$/import Brownfield.GreenAdlerV2MC/
s/^import Brownfield\.GreenAdlerV3$/import Brownfield.GreenAdlerV3MC/
s/tl_adler/tl_adler_mc/g
s/^namespace Brownfield$/namespace Brownfield.MC/
s/^end Brownfield$/end Brownfield.MC/
s/^#print axioms Brownfield\./#print axioms Brownfield.MC./
