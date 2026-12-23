# PREDICTIONS — STATUS-vir row 911: cJSON_Minify v1.7.10 against native ASan at the REAL source, under row 910's two rules

Pinned 2026-12-08 by the 245th vir head on local branch `brownfield-layer`, BEFORE any edit of tools/cjson_minify_diff.py and before
any run of it on v1.7.10. Row 888 ran T's term for row 887's S2 STAND-IN (void → int, `!` → `== 0`) against the native table and
found 199,998 of 199,998 agreements. Row 887's survey left a clause open: "T-vs-native agreement fails on cJSON once its two rules
exist". Row 910 wrote the rules (`--void-ret`, `--bool-not`; RESULTS-T-VOIDNOT), so this run closes it either way.

## The change
tools/cjson_minify_diff.py gains `--ll PATH` (default: the S2 stand-in, as now) and `--kw NAME[,NAME…]` (T keywords set True in
every mode; default none). With neither, its run is row 888's.
## The run
python3 -I tools/cjson_minify_diff.py tools/llvm2s1.py --ll object-NEXT887/obj/cjson_minify_v1710.O0.ll --kw voidret,boolnot
(the table object-NEXT887/diff888/cjson.native.txt unchanged: native v1.7.10 and S2 agree on all 11,111, row 888 N2).

## Predictions
CD1  All 18 modes ACCEPTED (16 D16, C, H).
CD2  Each mode agrees on 11,111 of 11,111; `modes 18, runs 199998, agree 199998, differ 0`; rc 0.
CD3  PROBE form 251 in each of the 9 movechk modes (8 D16 with movechk=1, and H), 0 in the other 9: row 888's figures exactly.
CD4  Without `--ll`/`--kw` the tool prints row 888's diff.out lines (MODE, AGREE, summary) byte for byte at the new T.
CD5  The row 893 gate holds on the new option: with `--ll` at v1.7.10 and a table one row short, rc 2 and REFUSED.
CD6  Without `--kw`, `--ll` at v1.7.10 prints every mode REJECTED (`outside the first subset`) and refuses to score (rc 1, runs 0).

## What would show this page wrong
A FALSE above; a mode where v1.7.10's term and S2's disagree in a count; the table edited.
