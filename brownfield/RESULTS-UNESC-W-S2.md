# RESULTS-UNESC-W-S2 — STATUS-vir row 823 S2: the W twin's inner copy loop, D6's proof text ported once per tag — 4 of 4 HOLD

Scored 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-S2 as pinned at 5cf6a809
(before either build). **The helm's condition (@130,049,419), stated with the result: under `--in-tag` the caller's pointer array
holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## The result
`w13V1` and `w13V2`: the inner copy loop of sudo 1.9.5p2's set_cmnd W twin (blocks 13–22, the unescape of one argument with the
room check) meets D6's VALUE invariant from block 13, for from's tag 1 (reading s1) and tag 2 (reading s2), with block 21's NULL
exit a hypothesis as D6 left it. The proof is D6's own tactic text (GreenUnescD6CvJV1's d3V/d9V/d10V) under S2a's slot map and
nothing else: green at the first build. This measures the port's cost at its floor: the dispatch rules of S1 (StepW4) made every
read through a tag a read of the tagged region, and no proof step changed.

## Scoring
| id | verdict | evidence |
|---|---|---|
| US2-1 | HOLD | A fresh regeneration at scoring `cmp`s 0 for both generated files, as at the pin. |
| US2-2 | HOLD | bf-891 (`Brownfield.GreenUnescWJV1`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; built in 8.3 s (the log's line); `w20V1`, `w13V1`, `w20V2`, `w13V2` each `[propext, Classical.choice, Quot.sound]`. |
| US2-3 | HOLD | bf-892 (`Brownfield.GreenUnescWJV1Red`): `saltbuild EXIT=1`; exactly 2 errors (A 0, B 2), at 24:14 (`w19V1_L2`) and 30:14 (`w19V1_J`), each `Application type mismatch` on the CPS hypothesis in `exact jWv H rfl rfl`; 0 `Stack overflow`. |
| US2-4 | HOLD | 2 logs (bf-891, bf-892), the bottom of S2's priced 4–10. `git diff --name-only --diff-filter=MDR 5cf6a809^..HEAD` lists 0 files at this commit's parent. bf-892's two home paths rewritten to the committed form before the add. |

## What remains of the value theorem (S3, S4)
- S3: the OUTER loop and the entry. D6's GreenUnescD6CvJV2 (d1V's induction over the arguments, d11V/d13V/d14V/d17V/d18, nullV,
  d0V) crosses S2a's two DIFF blocks (`for.cond5`: W loads the tag from `*av`; `for.inc52`: W steps `av`) and W's 11 new blocks
  (D7's sizing walk over the tags, the malloc, the set-up). At each argument the tag read from NewArgv is 1 or 2 (`TagsW`), so the
  outer induction splits on it and calls `w13V1` or `w13V2`.
- S4: the claim against UnescWSpec's `joinW`, with `sizeW` the heap's size.
