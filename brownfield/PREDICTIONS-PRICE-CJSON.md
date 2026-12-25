# PREDICTIONS — PRICE-CJSON (STATUS-vir row 916), pinned before any tool reads cJSON_Minify's hardened term

Written 2026-12-08 by the 246th vir head on local branch `brownfield-layer` at 7865dcae. **No Lean.** Pinned ALONE: at this
commit no TL file, no cut_planner registration and no tool run on cJSON_Minify's hardened term exists. Read before pinning: the
C source (object-NEXT887/obj/cjson_minify_v1710.c), T's flag handling (tools/llvm2s1.py, `translate`'s header and `main`), the
template pages (PRICE-MUSL-M2-X86, PRICE-MUSL-M2-X86-S3, PRICE-UNESC-W-X86, PRICE-MUSL-DNEXPAND, CARES-WHOLE-SUMMARY) and
M2's weighted output (object-MUSL/price-863-dn_m2_j.out). NOT read: the .ll's body, or any T output for this function beyond
row 911's mode verdicts (RESULTS-CJSON-DIFF ADDENDUM 3).

## The subject
cJSON_Minify v1.7.10 (object-NEXT887/obj/cjson_minify_v1710.O0.ll), T's HARDENED term in the convention of the terms already
through x86 (cut_planner.EXTRA's row-790 recipe: `--layer --no-default --cap-var --movechk --poison-join`) plus `--void-ret`
(row 910). It is registered as `cjson_j` in cut_planner.EXTRA, with the TL file `Brownfield/TL_cjson_minify_mcvj.lean` written
by T (never by hand) and a TL-REPRINT.tsv row.

## Predictions
- **PC1 — registration, red first.** (a) With the EXTRA entry and the tracked TL file but no TL-REPRINT row, tools/tl_reprint.py
  exits rc 2 and names the file; (b) with the row, rc 0 over a population of 72 (71 rows + 1 EXEMPT); (c) weighted_planner's
  CP1 subject control prints IDENTICAL for `cjson_j`.
- **PC2 — the two row-910 rules in a layer term.** `--bool-not` reads nothing: T's info has no `boolnot` key at these flags, and
  the `--lean` text with and without `--bool-not` is byte-identical (the rule is outside layer mode; row 511's layer reading takes
  the `xor i1`). `voidret` is in info with count 1 (one `ret void` at -O0).
- **PC3 — size.** Between 45 and 65 blocks (T's labels), against M2's 28 and v1.1.2's 32. The TL file is between 1.2× and 3× M2's
  65,427 B, and below the c-ares whole's 323,692 B.
- **PC4 — loops.** Exactly 4 loop headers (a block some later-tagged block jumps back to): the outer `while (*json)` and the
  three inner loops (the `//` comment, the `/*` comment, the string literal).
- **PC5 — stage-3 weight** (`weighted_planner.py --price cjson_j`). WALKED sum between 1,000,000 and 3,000,000 (M2 1,643,180);
  no block above M2's heaviest, 240,132; at most 2 blocks FLAGGED (≥ θ = 200,000).
- **PC6 — x86 census** (a new tools/cjson_x86_census.py: dn_x86_census's population plus `dn_v2_j` and `dn_m2_j`, the 17 terms
  through x86, each by CP1). NEW: exactly one feature, `info:voidret`; no NEW `code:`, `opd:` or `letE<-` feature. MORE: at most
  2 features. Γ₀: 1 cap.
- **PC7 — parameters** (dn_x86_census's PARAMETERS reading). 0 PLAIN Int parameters: `json` enters as the term's one cap, so no
  B1-style caller contract rides with cJSON's readings.
- **PC8 — the templates' measured logs** (a new tools/chain_logs.py: for each RESULTS file of a chain, the `bf-N` logs it cites,
  ranges included; a log cited at two stages is counted at the earlier and printed SHARED; a cited log missing from logs/ is
  refused). It reproduces PRICE-MUSL-M2-X86's v1.1.2 figures: 32 logs, bf-963 to bf-994; S12 3, S3 8, X1/X2 5, M C B R G 13,
  main 3. Its selftest reds a range-parse mutant, a missing log and a double count.
- **PC9 — the outcome.** By the rule below, cJSON from its SPEC through the walk is priced BELOW the c-ares whole's measured
  chain (SPEC through X86-MAIN) and ABOVE M2's measured x86 chain (S12 through main): M2 entered x86 with its L2 value proved,
  and cJSON has none.

## The rule for the page's estimates (fixed here, before the measurements)
Each stage's range is [the cheapest template's actual at that stage, the costliest's], over the templates that ran that stage
(M2, musl v1.1.2, the c-ares whole). It is widened only for a MEASURED reason written beside it (a NEW feature that needs a
rule, a FLAGGED block, more loops than the template). A stage no template ran is priced as UNPRICED, or by a named analogy
marked as such.

## What would show this pin wrong
A tool run on cJSON's hardened term before this commit; a figure above that the page quotes without its tool's output beside
it; a stage range that does not follow the rule.

## LIMITS
PC3 to PC7 are expectations formed from the C source and the M2 page, not from the IR. PC8 checks a figure an earlier page
states. PC9 is about the page's own arithmetic. None is a proof cost: a price is a forecast in logs.
