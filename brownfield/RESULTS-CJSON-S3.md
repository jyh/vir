# RESULTS-CJSON-S3: the outer loop of cJSON_Minify v1.7.10, in step lemmas (row 1049, L2 S3)

Scored 2026-12-21 by the 316th vir head, on local branch `brownfield-cjson`, against PREDICTIONS-CJSON-S3 (99ee47dd; Addendum 1 at f9ab7f2b). Three builds: bf-1382 red, bf-1383 green (the file in 8.3 s), bf-1385 the reds.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**In one line:** for each of the five ways the text can go on at the outer loop, the statement at its header follows from the statement at a shorter text, or at the header of a comment at the same text; at the text's end (`top_end`) it holds with nothing asked.

| id | verdict | measured |
|---|---|---|
| CL1 | **HOLDS** | bf-1383 `saltbuild EXIT=0`, the second build; the 11 names on propext, Classical.choice, Quot.sound |
| CL2 | **HOLDS** | no option in the file |
| CL3 | **HOLDS** | no statement changed between the builds |
| CL4 | **FALSE** | bf-1382 failed in the nine tests, at one cause, and nowhere in part 3 |
| CL5 | **HOLDS** | bf-1385 `saltbuild EXIT=1`, 4 errors, at 14, 18, 22 and 29, of the kinds pinned |

**A lemma for each block, and the ways by putting them together.** S2 ran the blocks of each way again for each lemma. Here each block is run once: 17 lemmas for the blocks that S1 and S2 had not met and 4 for the way back (43 to 46),
and the ways are terms with no tactic but `omega`. With them every block of the 49 has been run but block 1, the return at a NULL json, which the term never enters. The longest way, a plain slash, passes 11 blocks before the common way back.

**What it is not.** No theorem about a run: that is S4 (RESULTS-CJSON-S4.md).

**Read by a non-author the same day (row 1050, the 317th head): it holds.** The 21 blocks, 17 of them new, counted again from the files; between bf-1382 and bf-1383 nine lines of proof changed and no statement. One sentence corrected: the first one said "six ways" and counted the end of the text, which asks for nothing.
