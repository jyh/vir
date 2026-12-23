# Row 555, crc32_z_V1 safety (PREDICTIONS-CRC32-TRIPLE CS5): the two reds, pinned AFTER the green (bf-182) and BEFORE any run

Written by tools/mk_crc32_reds.py (refuses a line whose old text differs). Each is Brownfield/GreenCrc32.lean at the green with
the named lines changed, built as one audit at P2. The author's expectation, written before the run:

| red | the lines | expected |
|---|---|---|
| A | PostC :36 and TC :40: the table region given 255 cells (the claim's statement at :146 keeps 256) | **THREE errors.** (1) **:99**, c6's `refine jC (ih …)`: `vrunC` stops at block 7's table load, because and255 gives j < 256 and ldR now needs j < 255 (index 255 is out of the region). (2) **:117**, c3's `refine jC (ih …)`: the same stop, at block 4's first table load. Both are SEMANTIC: a crc with (crc ^ b) & 0xff = 255 faults. (3) **:149**, the claim's `exact jC (c0 …)`: c0's TC has 255 cells and the statement has 256. This one is a statement mismatch, not semantic. 0 errors elsewhere (c8 and c9 load no table). |
| B | :145, hlen weakened to `≤ Lb + 1` | **ONE error, at :149**: the `by omega` for c0's hL (len ≤ Lb) fails, because len = Lb + 1 is now allowed, and the last byte's load would read one past buf. |
