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
- The expected classes are the CLASSES rule's. The arms pin the tool to that rule; they do not check the rule.
- No workflow runs the census's selftest or the mutants.
- The pin-before-change order is shown by commit ancestry only.
