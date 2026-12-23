# RESULTS — STATUS-vir row 744 step 5: crc32 (pinned 97f84f7) — RED at the first build, re-pinned as 5b

Scored by the 176th vir head on local branch `brownfield-layer`, as the pin stands. The order: the probes bf-572 and bf-573; the
pin with its red generator (97f84f7); the object and red, committed before any build (0de54f1); ADDENDUM 1 (fc6a9bc); bf-574
(RED); the log (4fa8535). The diagnosis and the repair are PREDICTIONS-HARDENED-GS-5b (ad11492) and RESULTS-HARDENED-GS-5b.

| id | measured | verdict |
|---|---|---|
| GV1 | `tools/open_census.py` over the object (empty dry dir): **0 findings**, index 4,821. `tools/mk_ground5_red.py --check`: EQUAL. | **HOLDS** |
| GV2 | bf-574, the FIRST build: **`saltbuild EXIT=1`**, five errors in the `error: file:line:col` form (0 in the other order), three causes: maximum recursion depth at :63:2 (`HTCr_lookup`'s `show`) and :80:75 (`dZT`'s membership argument; a linter failure at :79:0 follows from it), the elaborator unfolding the 256-insert table map one insert at a time; `(deterministic) timeout at whnf` at :310:0 (`repCr_T`, 256 cells, no heavy-decide option); `(kernel) unknown constant repCr_T` at :314:8, from it. | **FALSE AS PINNED** |
| GV3 | The red was not built against this object (the object did not build); red 8 was regenerated from the repaired object under 5b. | **NOT RUN** (carried to GW3) |
| GV4 | Not measured at this object. | **NOT REACHED** (carried to GW4) |
| GV5 | 1 log (bf-574) against the bound 4; the step's total is counted under 5b. | **HOLDS so far** |

**GV2 false as pinned.** What passed in bf-574 (axiom lines printed): `lookup_insTCr` and `okCr` on the three axioms,
`bytesCr_eq` on [propext]; `tblInR` and `cellT_toNat` raised no error.

## The miss
X86WitEv's two-region code worked because its second map is `Store.fill` of 3 cells; carried over to a 256-insert map, every
elaborator defeq that meets a projection on one side unfolds the whole map. Nothing in the probes exercised a defeq against
the store (bf-573 used it only under `#eval` and the kernel). `repCr_T` lacked the `set_option` lines every other heavy decision
in these files carries: a transcription slip of mine.
