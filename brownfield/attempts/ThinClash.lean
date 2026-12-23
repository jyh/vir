import Brownfield.S2B.NoOvfSrcB
import S3.Sem3
/-!
STATUS-vir row 578, PREDICTIONS-S2B-THIN TH6: the CONTROL for TH2's clash test. The FAT chain (its top, NoOvfSrcB) beside S3's
root module must FAIL at the import: the fat chain re-declares the originals' names in namespace VIRC, and S3.Sem3 imports
VIRC.S2. If this file elaborates, TH2's header could not have failed, and TH2 measures nothing.
-/
#check @VIRC.compile_refines_noovf
