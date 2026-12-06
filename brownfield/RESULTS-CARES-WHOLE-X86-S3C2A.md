# RESULTS-CARES-WHOLE-X86-S3C2A — STATUS-vir row 801, stage S3c-2a: class D of the whole of c-ares WITHOUT its two flagged blocks

Scored 2026-12-06 by the 191st vir head against PREDICTIONS-CARES-WHOLE-X86-S3C2A as pinned (c89c37a). Two logs of record,
bf-818 (green) and bf-819 (red), after two declared probes (bf-816, bf-817). **All four predictions HOLD.**

## Verdict
- **In range at stage 3:** the OPT memset and the length.
  - `w47F`: block 47 is in range at every state with 0 ≤ q ≤ 2^61 + 5, given block 51 where the memset leaves it.
  - `w52R`: the length and its two selects, to the skeleton's exits, at 0 ≤ q ≤ 2^61 + 16.
- The memset's store at `q + toInt w6137`, with q free, closed once the counter's bound was stated as an Int beside it
  (`toInt_lt11`).
- **Not here, measured (bf-816):** b46 at 802,316 and b51 at 608,599 heartbeats uncut. These are the gep-chain blocks, and
  each copies its store sequence into both arms of a movechk guard. They are S3c-2b's cuts.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| D1 | bf-818 `Brownfield.S2B.SrcWj3`: `saltbuild EXIT=0`, 0 errors (`:L:C:` 0, `^error` 0), 0 `sorry`, module 7.1 s; the 7 axiom lines on `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| D2 | 0 timeout lines (bf-817's maximum w52R 147,131) | **HOLDS** |
| D3 | bf-819 `attempts/SrcWj3Red.lean`, after bf-818: `saltbuild EXIT=1`, ONE error (`:L:C:` 1, `^error` 0) at **22:51**, "Application type mismatch" | **HOLDS** |
| D4 | 4 logs: bf-816 and bf-817 probes, bf-818, bf-819 | **HOLDS** |

## Limits
- b46 and b51 are open (S3c-2b), so `w46F`, block 46 in S3b's H46 form, is not yet proved. Stage 3's composition (S3d) waits
  on it.
- bf-816's assembly slip: a block-52 hypothesis that fixed w6137, which the OPT path changes. It is recorded for S3c-2b's
  `w46F`: quantify w6137 as well as q and buflen.
