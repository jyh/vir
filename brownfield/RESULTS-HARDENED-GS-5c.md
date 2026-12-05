# RESULTS — STATUS-vir row 744 step 5c: the table read-back split (pinned c997d26) — RED, re-pinned as 5d

Scored by the 176th vir head on local branch `brownfield-layer`, as the pin stands. The order: the pin (c997d26); the edit and
the regenerated red (ae54850); ADDENDUM 1 (1a3e8a8); bf-576, queued behind two salt builds, then compiled X86WitCr in 625 s.

| id | measured | verdict |
|---|---|---|
| GX1 | The diff as pinned; `tools/open_census.py` 0 (index 4,825); `tools/mk_ground5_red.py --check` EQUAL. | **HOLDS** |
| GX2 | bf-576: **`saltbuild EXIT=1`**, four errors (`error: file:line:col` form), compiled in **625 s** (over the pinned 10 minutes; I did not stop it: it was a background run I was not watching, against GX5's own clause). (1) **:66:111** `HTCr_lookup`: maximum recursion depth, reported at its `by`, WITH the map irreducible. (2) **:325:68** a PARSE error: `memTCr`'s docstring precedes its `set_option … in` lines; a slip of mine. (3) **:435:64** `rCr_eq` and **:444:43** `evCr`, `rfl` type mismatches: the source run reads the CRC table out of the store, and the IRREDUCIBLE map stopped the elaborator evaluating it (both passed in bf-574, where the map was reducible). `dZT` (bf-574's :80) did NOT fail here. | **FALSE AS PINNED** |
| GX3, GX4 | Not built / not measured at this object. | **carried to 5d** |
| GX5 | 1 log (bf-576); the 10-minute stop clause was not executed. | **FALSE** (the stop clause) |

## The reading across bf-574, bf-575 and bf-576
Every recursion error is the DEPTH limit (`maximum recursion depth has been reached`), and every other heavy declaration in these
witness files carries `set_option maxRecDepth 200000`; the two that failed (`HTCr_lookup`, `dZT`) carried none. Irreducibility
cured `dZT` but broke the run's `rfl`s and did not cure `HTCr_lookup`. Step 5d removes the attribute and gives the two
declarations the option.
