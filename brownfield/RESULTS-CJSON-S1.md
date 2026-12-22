# RESULTS-CJSON-S1: the statement layer of cJSON_Minify v1.7.10 (row 1048, L2 S1)

Scored 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`, against PREDICTIONS-CJSON-S1 (9e9159b4). Three builds: bf-1376 red, bf-1377 green (the file in 5.5 s), bf-1378 the reds.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**In one line:** the claim is stated (`CjClaim`: on every closed text, at every address, no run faults, and one that returns leaves the SPEC's buffer), it follows from one statement about the outer loop (`claim_of_top`), and it is not proved *[row 1049: it is now, `cj_claim`, RESULTS-CJSON-S4.md]*.

| id | verdict | measured |
|---|---|---|
| SJ1 | **HOLDS** | bf-1377 `saltbuild EXIT=0`, the second build; the 12 names on propext, Classical.choice and Quot.sound at most |
| SJ2 | **HOLDS** | no statement changed between bf-1376 and bf-1377; one rule was added |
| SJ3 | **HOLDS** | bf-1378 `saltbuild EXIT=1`, 4 errors, at lines 19, 24, 29 and 34 |
| SJ4 | **FALSE** | bf-1376 failed at a missing parenthesis, at a length that `omega` did not have, and at the store of block 47 |

**Found on the way.** The layer's steppers had no rule for a store into a lone region: every program before this one stores into the right one of two. `st1` is that rule, four lines from `stR`; `vrunC` is the stepper with it. It is the
in-place shape that PRICE-CJSON named as its first risk, and so far it has cost one rule and three lemmas on lists (`cur_read`, `cur_store`, `cur_end`).

**What it is not.** Nothing is proved about a loop. `pre_D3` and `post_D3` show that the claim's premises can be met and that one run agrees with it, at `{"a" : 1}`.

**After the non-author read (row 1047, the 316th head, the same day): the statements are what the predictions say, but for one word.** `Triple` is partial, and this page, the predictions, the price page and two comments in the file said that the
term "returns" or "ends". `CjClaim` does not say that: a term that loops for ever would meet it, and v1.7.11 of this function does loop for ever on `/a` (PRICE-CJSON.md, section 4). The sentences are corrected, no statement is. That the term
returns is to be proved with S4 *[row 1049: `cj_total`]*.
