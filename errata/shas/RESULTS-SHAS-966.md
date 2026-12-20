# RESULTS — four arms for what the sweep does not reach (row 966)

The predictions are `PREDICTIONS-SHAS-966.md`, pinned at fc32224a before the tool changed. Its addendum (30d37375) records the
one miss and pins one more mutant before that mutant was run. The arms, the mutants and the widened pins are 250538d3, and
the dated note on `RESULTS-SHAS-964.md` is 3ebe6f9d. The branch is off d16d1950 and takes in row 964's later commits, up to
d0efa752.

## The arms
| arm | the rule reads | the new mutants that fail it |
|---|---|---|
| A24-window-edges | MARKED at 75 before and at 195 after; no class at 76 and at 196 | M29, M30 and M31 (a window of 100, 199 and 201 after), M32 (81 before) |
| A25-two-after | MARKED: the nearer of two marks after | M33 (the later one decides) |
| A26-two-before | MARKED: the nearer of two marks before | M34 (the farther one decides) |
| A27-holding-mark | MARKED: the mark that holds the token | M35 (it counts at distance 2) |

M36 drops `LOCAL` from the marks, and fails A23, A24, A25 and A26.

## The predictions, scored
- **PT1 HOLDS.** The selftest reads 36 arms, 0 failed, with no change to the rule.
- **PT2 HOLDS.** Applied to the tool as it was before this row, M29 to M35 each pass all 32 arms. At the head each is killed and
  fails exactly its one arm.
- **PT3 is FALSE on M1, and holds on the rest.** Before any pin was widened, `mutants_964.py` read 28 killed and 24 as pinned.
  M6, M8 and M16 failed exactly the arms predicted. M1 was predicted to fail A24 to A27 and failed A27 only. Its name says
  "no mark", but it leaves `LOCAL` in. The same wrong reading was in a docstring of row 964, where it is corrected
  (`RESULTS-SHAS-964.md`, its addendum). After widening, `mutants_966.py` reads 36 run, 36 killed, 36 as pinned, and
  `mutants_964.py` 28 of 28.
- **The addendum's M36 HOLDS.** At the head it fails exactly A23, A24, A25 and A26. Applied to b3203616's tool, which has no A23,
  it passes all 31 arms.
- **PT4 HOLDS, before the push.** At d16d1950 the two tools' census TSVs are byte-equal, with the MetaPRL arm's stores and
  without them. `KNOWN-SHAS.tsv` is unchanged. The census at the pushed head is the check for this page's own cites, and it
  is not on this page, because a page cannot cite its own head.
- **PT5 HOLDS, read from d0efa752.** Between d0efa752 and 3ebe6f9d the existing files changed are `sha_census.py`,
  `mutants_955.py`, `mutants_957.py` and `RESULTS-SHAS-964.md`, which shows 0 removed words. The prediction said from
  d16d1950. From there the diff also has row 964's later docstring commits.

## Limits
- The arms test one `LOCAL` or `local <sha>` mark shape each. Three marks in one window are not tested, nor a mark that the
  window's edge cuts.
- The expected classes are the CLASSES rule's. The arms catch the named mutants, not every change that breaks that rule, and they do
  not check the rule. *(2026-12-19: this said that the arms pin the tool to the rule. The non-author read of #165 found five
  changes that break it and pass all 36 arms.)*
- No workflow runs the census's selftest or the mutants.
- The pin-before-change order is shown by commit ancestry only.

## Addendum (2026-12-19): A23 compares the pairs
Two non-author reads of #161 at d0efa752 found that A23 checked the number of pairs it reached and not the pairs. Addendum 2 of
`PREDICTIONS-SHAS-966.md` is pinned at fd573ba9, and the change is acb2e32d. The branch takes in master c4c2ddc7 at 169d58e5.

| applied to | 169d58e5's tool | the head's tool |
|---|---|---|
| no change | 36 arms, 0 failed | 36 arms, 0 failed |
| M25 (a wrong rule) | fails A23 | fails A23 |
| M37 (the distance after from 2 to 196) | passes | fails A23: 14,550 of the window's pairs reached |
| M38 (one distance before for every row) | passes | fails A23: 195 reached |
| M39 (one pair twice, its neighbour never) | passes | fails A23: 14,624 reached |
| M25 and M39 together | passes | fails A23: 14,624 reached |

- **PT6 HOLDS.** M37, M38 and M39 each pass all 36 arms of 169d58e5's tool, and each fails exactly A23 at the head.
- **PT7 HOLDS.** M25 is a wrong rule that only the pair (75, 74) shows. With M39 beside it, the old check let it through.
- **PT8 HOLDS.** No older pin changed. The selftest reads 36 arms, 0 failed, and A23 reads 14,625 of 14,625 pairs, reaching
  14,625. `mutants_966.py` reads 39 run, 39 killed, 39 as pinned, and `mutants_964.py` 28 of 28.
- **PT9 HOLDS, before the push.** At 169d58e5 the two tools' census TSVs are byte-equal, with the MetaPRL arm's stores (2,035
  tokens) and without them (2,033). `KNOWN-SHAS.tsv` is unchanged. Both read rc 1 on 5 unknown rows, which are this page's
  cites of the branch's own commits, not yet pushed.
- **PT10 HOLDS.** The files changed since 169d58e5 are the five named, and none is added. `RESULTS-SHAS-964.md` shows 0 removed
  words against c4c2ddc7.
- Both reads also name the window's edge before the token, and one the window after it cut as far as 79. A24 tests both
  edges (M29 to M32), and was built before the reads.
- **The limit that stays:** the window's set is written from the same two numbers and the same mark length as the sweep, so a
  wrong window in CLASSES, or a longer mark, moves both.

## Addendum 2 (2026-12-19, row 971): the run at distance 20
The dated note on `RESULTS-SHAS-964.md` says that the holding-mark change fails its arm at distance 2 as well as 20, and that this page
has the runs; it had the run at 2 (M35) only. `mutants_971.py` adds the run at 20, M40, and it fails exactly the arm that M35 fails:
`MUTANT M40-holding-mark-at-20  rc=1  failed=['A27-holding-mark']  pinned=['A27-holding-mark']  KILLED  AS PINNED`. The predictions
and the scores are `PREDICTIONS-SHAS-971.md` and `RESULTS-SHAS-971.md`.
