/- Row 686 (O95, s3): the RED control for probes/ZxWit.lean. zx_add asked at width 65, past the machine word: its premise
   `65 ≤ 64` is false. Expected: exactly ONE error, at that `decide`. -/
import S3.ModRep

namespace S3.W686R
open S3

theorem red_zx_add : zxW 65 (rep (1#65) + rep (1#65)) = rep (1#65 + 1#65) := zx_add (by decide) _ _

end S3.W686R

#print axioms S3.W686R.red_zx_add
