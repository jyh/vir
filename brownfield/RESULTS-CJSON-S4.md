# RESULTS-CJSON-S4: what cJSON_Minify v1.7.10 does on every closed text (row 1049, L2 S4)

Scored 2026-12-21 by the 316th vir head, on local branch `brownfield-cjson`, against PREDICTIONS-CJSON-S4 (596d5d56; Addendum 1 at f9ab7f2b). Two builds: bf-1384 green, the first (the file in 17 s), bf-1386 the reds. Rows 919, 1048 and 1049 together: 16 builds.
**DECLARED** (row 910): T reads `ret void` as `ret i32 0`; the term returns 0 where the C returns nothing.

**In one sentence** (`cj_runs`): from a buffer of |s| + 1 cells that holds a text s and its NUL, where every string and every block comment of s is closed, T's hardened term of cJSON_Minify v1.7.10 never faults, and it returns, and the buffer
then holds the bytes that the SPEC keeps, a NUL, and behind it what was there before.

## The theorems (`Brownfield/GreenCjJ4.lean`)
| name | what it says |
|---|---|
| `cj_claim` | `CjClaim` of S1, unchanged: at every address and for every closed text, no run faults and a run that returns leaves the SPEC's buffer, with any other memory beside it untouched |
| `cj_total` | the same, and the run reaches its return (there is one run from a state: `step₂_det`, compiler/VIRC/Converse.lean) |
| `cj_runs` | both as a sentence about runs, from the buffer alone, with no triple in it; the one to quote. Its premises are the text, that it is closed, and the buffer *[row 1050: it also asked that the store be well formed, which follows from the buffer; taken out, bf-1387]* |
| `cj_D3` | `{"a" : 1}`, from a store that L2's own operations build: no premise is left |

With `refuted_D1` and `refuted_D2` (row 919) the two halves stand in one model: on a closed text the term is safe and right, and at the two texts of CVE-2019-11834 and CVE-2019-11835 nothing at all can be proved of it, because it reads behind the buffer.

## Scores
| id | verdict | measured |
|---|---|---|
| CF1 | **HOLDS** | bf-1384 `saltbuild EXIT=0`, the first build; the six names on propext, Classical.choice, Quot.sound |
| CF2 | **HOLDS** | `cj_claim : CjClaim`; no statement of S1 to S3 was changed for it |
| CF3 | **HOLDS** | `totalise` rewrote 84 declarations, `st1` among them, and the kernel took them; no rule was added |
| CF4 | **HOLDS** | none of the three names occurs in the five |
| CF5 | **HOLDS** | bf-1386 `saltbuild EXIT=1`, 5 errors, at 13, 17, 21, 25 and 29, of the kinds pinned |
| CF6 | **HOLDS** | bf-1387 `saltbuild EXIT=0`, the first build; the six names on the same three axioms; 84 declarations |

**Why it was short.** The price for S3 and S4 had been 8 to 51 builds by the templates, and 3 to 8 after S2; it took 5, two of them the controls that must fail. The SPEC reads one byte for each step in one of six modes, four of them the term's own loops, so the loops' statement was the SPEC with a prefix, and the
statement had been run on 13,124 inputs before any proof (its first version was false in three places, and the run said so). What is new in this program, writing in place, is three lemmas on lists and one rule.

## What it is not
- T's term, not the C: no theorem covers T. What ties them is the comparison of runs (RESULTS-CJSON-DIFF.md).
- The source's term, not the machine's: nothing here is about x86. That half has not been started.
- Not every text that is not closed is refuted, but two *[row 1052, the same day: every one, RESULTS-CJSON-DOMAIN.md]*.
- The buffer is exactly |s| + 1 cells, and json is not NULL.
- v1.7.10 only. v1.7.11, which closed the two CVEs, loops for ever on `/a`, and T does not take it.
- "Closed" is the SPEC's word: `minify s` is not `none`. `/*/` is closed for this function.
- Read by a non-author the same day (row 1050, the 317th head): the theorems say what this page says, and every count came out again. One premise of `cj_runs` too many, above. The proofs were not read line by line: the kernel has them.
