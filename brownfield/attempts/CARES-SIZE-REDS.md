# STATUS-vir row 709 step 6 S6a, SZ5: the two reds, pinned AFTER the green (bf-385) and BEFORE either is built

Written 2026-12-04 by the 166th vir head by tools/mk_cares_size_reds.py from GreenCaresSizeV.lean at the green; each is a copy
with ONE line replaced (line numbers kept).

| red | file | the one-line diff | predicted |
|---|---|---|---|
| R1, the range | attempts/CaresSizeRedRange.lean | :87, block 1's `toIntS` step's range premise proved by `(by omega)` without z < 2^63 | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 87** (omega cannot bound c by 2^63; nothing else in the file reads z < 2^63). |
| R2, the value | attempts/CaresSizeRedValue.lean | :125, the claim's result `ofInt 64 (z + 2)` read as `ofInt 64 (z + 1)` | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 128** (the claim's `exact jZ (z1 …)`: the loop's result is z + 2). The control at `\.` instantiates the claim untyped, so it does not red. |

Errors counted in both orders, beside the EXIT line.
