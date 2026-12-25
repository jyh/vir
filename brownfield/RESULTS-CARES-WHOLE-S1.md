# RESULTS-CARES-WHOLE-S1 — STATUS-vir row 792 S1: the whole function's VALUE skeleton with four regions, scored

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S1, pinned at
23c4dec before any build (the pin commit adds five files and modifies none). Three logs: bf-700 (EXIT=1), bf-701 (EXIT=0), bf-702
(EXIT=1, the red file as predicted).

## Verdict
**S1 is green. 4 of 7 predictions HOLD; 3 are FALSE: WS1-2 as pinned, WS1-6, and WS1-7 as worded.** The whole's value skeleton elaborates over the hardened term:
- the chain, `splitN 110`;
- the spliced default;
- `sW`, with 24 slots read from T's initial tuple;
- `PostW`/`TWV`, with four exact-content regions.

The four smoke lemmas are green. Among them, `w54` stores into regions 4 and 3, and `w11` loads from and stores into region 2,
with its poison join closed by a byte fact at `call + (s_q + 2)`. Both step under the new `vrunVW`. The two-region stepper
steps neither (the control), and each of the four new rules is needed by the lemma that uses it (one mutant each, every one red,
beside a green twin in the same build).

## Scoring
| id | verdict | the measurement |
|---|---|---|
| WS1-1 | **HOLDS** | The committed generator at HEAD regenerates both files into an empty directory, `cmp` 0 each. The generator as pinned (`git show 23c4dec:…`) regenerates both PINNED objects, `cmp` 0 each. |
| WS1-2 | **FALSE as pinned** | bf-700: `saltbuild EXIT=1`, ONE error (:76:12, in `w53`), 0 `sorry`. The cause was a generator defect, not the design: `w53` applied `w55` as `w55 (s_retval := 8#32) ..`, and the ellipsis kept filling explicit binders PAST `TWV`, into `Triple`'s own ∀. That gave 35 arguments for 30, so the argument was the unfolded `Triple` body ("Application type mismatch"). The fix is one line in the generator: `w55` is applied to its 30 arguments, the section's ten and then one per non-cap slot. No statement changed. The fix commit is 4c623b6, and bf-701 is then green: `saltbuild EXIT=0`, 0 errors in both orders, 0 lines containing `error` or `sorry`. Its nine axiom lines are `wj_chain` [propext] and the other eight [propext, Classical.choice, Quot.sound]: ldM, stM, st3, st4, w55, w53, w54, w11. No `sorryAx`. |
| WS1-3 | **HOLDS** | In bf-700 and bf-701, `wj_chain`, the length example, `wj_default` and `FatWj_subst` elaborate by `rfl` with no `set_option`. In bf-700 none of them carries an error and `wj_chain` prints [propext]. The whole file built in 3.9 s (bf-700) and 2.1 s (bf-701). Size was no resource wall here, as at stage 0a. |
| WS1-4 | **HOLDS** | bf-702: `saltbuild EXIT=1`. `w54_J` (:74:22) and `w11_J` (:84:18) are red, one error each, on their `exact jWj` lines. |
| WS1-5 | **HOLDS** | In the same build, `w11_noLdM` (:94:18), `w11_noStM` (:104:18), `w54_noSt3` (:111:22) and `w54_noSt4` (:118:22) are each red, one error on its `exact jWj` line. `w54_green` (exact at :57) and `w11_green` (:67) carry 0 errors. bf-702 has exactly 6 errors in both orders, in exactly those 6 declarations. Its two other lines containing `error` are `error: Lean exited with code 1` and `error: build failed`. |
| WS1-6 | **FALSE** | 3 logs (bf-700, bf-701, bf-702) where 2 were predicted; the extra log is bf-700's generator defect. That is inside S1's priced 1–3. |
| WS1-7 | **FALSE as worded** | At scoring, `git diff --name-only --diff-filter=MDR 23c4dec^..HEAD` lists 1 file, PRICE-CARES-WHOLE-0B.md. This scoring's own commit (the one that adds this file) added ADDENDUM 3 to it and annotated ADDENDUM 2's superseded sentence: a record, not an S1 object. Through the last OBJECT commit, `23c4dec^..4c623b6`, the list is 0: every file the row changed after the pin (the generator, the green file) was ADDED by the pin. The range should have ended at the last object commit, as the 178th head's card addendum says. |

## What each red measures, and its limit
- **Where the error falls.** Each red declaration's one error falls at column 18 or 22 of its `exact jWj` line: the first `rfl`
  (`ha`). The stepper stopped short of the jump, so `jWj`'s expected type `.app FatWj ?a` could not meet the goal, and `?a` stayed
  unassigned under `Atom.eval ?a = some _`. The error is therefore a consequence of the stop, not a print of the goal.
- **The limit.** The op at which each mutant stopped was NOT observed (no goal state is printed). What IS measured is that each
  red declaration differs from a green twin in the same build by exactly one stepper rule (`_J`: all four) and by nothing else.
- **The prediction's own reading, not tested here.** From the rules' statements, each mutant stops at the first op its missing
  rule covers. For `_noStM` that is the heap store. For `_noSt4` it is the buflenp store, the first in b54. `st3` and `st4`
  each match a store into the wrong region syntactically and then fail at `hvs`'s `rfl`, as `ldL` does for a heap load.

## What S2 can now rely on (measured here)
- **Stepping.** `vrunVW` steps:
  - a heap load and a heap store at region 2, `call + (q + k)`;
  - the two cell stores, regions 4 and then 3;
  - a poison join on a heap byte, given the byte fact in the form `0 ≤ gC (call + (s_q + 2)) ∧ gC (call + (s_q + 2)) ≤ 255`.
- **The per-block triple.** `TWV` takes the four bases, `Ln Lc fn v0 hC hB hL`, the tag, the 20 non-cap slots in T's layout order
  and `gC gB gL`. A jump between blocks closes by `jWj (H …) rfl rfl`, as in the writer.
- **No `post_ex3`.** The value post is exact. ADDENDUM 2's `post_ex3` belonged to a safety post the value files never use: they
  name 0 of GreenCaresSafe's safety lemmas.
- **Untested.** No smoke lemma reads name, so a name load at region 1 under `vrunVW` is not tested here (it is `vstepVJ`'s own
  `ldL`, unchanged). Neither is a block with a MOVECHK probe.

## Files
- `Brownfield/S2B/StepW.lean`, `tools/mk_cares_whole_s1.py`, `Brownfield/GreenCaresWholeJ.lean`,
  `Brownfield/GreenCaresWholeJRed.lean`;
- logs/bf-700.log, bf-701.log, bf-702.log, with home paths redacted as in earlier logs.
