# RESULTS — three dated notes from the read of #157 (row 963)

The predictions are `PREDICTIONS-SHAS-963.md`, pinned in this branch's first commit (94945599), before any page changed. The
three dated notes are one commit (82a0a28f): one on `PREDICTIONS-SHAS-959.md` and two on `RESULTS-SHAS-962.md`. No tool
changed. The row comes from a non-author read of #157 at 3c25d604: 0 HIGH, 0 MED, 1 LOW, 2 NOTE. All three are taken here.
#157 merged as a3594c94, whose tree is 3c25d604's.

## The runs
The run shape is the one in `RESULTS-SHAS-955.md` ("The run"), with `--forge`, run once with the MetaPRL arm's stores and
once without them. The table is generated from the runs' printed lines and TSVs.

| rev | the MetaPRL arm's stores | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | FORGE | NOWHERE | rows outside this directory | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| cd8edbba | with them (24) | 1,855 | 1,257 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 1,749 | 0 + 0 | 0 |
| cd8edbba | without them | 1,853 | 1,257 | 212 | 27 | 21 | 39 | 30 | 0 | 267 | 1,747 | 0 + 0 | 0 |
| 3c25d604 | with them (24) | 1,879 | 1,281 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 1,749 | 0 + 0 | 0 |
| 3c25d604 | without them | 1,877 | 1,281 | 212 | 27 | 21 | 39 | 30 | 0 | 267 | 1,747 | 0 + 0 | 0 |
| 82a0a28f | with them (24) | 1,896 | 1,298 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 1,749 | 0 + 0 | 0 |
| 82a0a28f | without them | 1,894 | 1,298 | 212 | 27 | 21 | 39 | 30 | 0 | 267 | 1,747 | 0 + 0 | 0 |

The 17 new tokens at 82a0a28f are PUBLIC cites of two commits now on master, 3c25d604 (14) and cd8edbba (3): 14 on the
predictions page and 3 in the two notes on `RESULTS-SHAS-962.md`. The note on `PREDICTIONS-SHAS-959.md` cites none. This
page adds cites of this branch's own commits. Before a push they read PRIVATE, and unknown. The census at the pushed head
is the check, and it is not on this page, because a page cannot cite its own head.

## The predictions, scored at 82a0a28f
- **PR1 HOLDS, before the push.** The census reads rc 0 with 0 unknown rows. Outside `errata/shas/`, the 1,749 TSV rows
  (class, file, line, token) equal 3c25d604's, row for row. `KNOWN-SHAS.tsv` is blob-equal to 3c25d604's.
- **PR2 HOLDS.** `sha_census.py`, the six `mutants_*.py` files and `KNOWN-SHAS.tsv` are each blob-equal to 3c25d604's. The
  selftest reads 31 arms, 0 failed. `mutants_962.py` reads 22 run, 22 killed, 22 as pinned.
- **PR3 HOLDS.** Between 3c25d604 and 82a0a28f the existing files changed are `PREDICTIONS-SHAS-959.md` and
  `RESULTS-SHAS-962.md`, with 0 removed words each by `git diff --word-diff=porcelain`. The one file added is
  `PREDICTIONS-SHAS-963.md`, and this page is added after it.
- **PR4 HOLDS.**
  - Each scale shape is live on its crafted line: the unchanged tool reads token A as CHECK, and the shape reads MARKED.
  - Each survives the selftest: rc 0, no arm failed.
  - Each gives a census TSV byte-equal to the unchanged tool's (1,896 rows).
  - Without the stores the census reads 2 fewer tokens, from the same two rows: `RESULTS-3.md` lines 43 and 78.

## W1: the imports, as read
| entry file | imports | its own directory on the path first |
|---|---|---|
| `mutants_955.py` | no sibling | no |
| `mutants_956.py` | `mutants_955` | no |
| `mutants_957.py` | `mutants_955`, `mutants_956` | no |
| `mutants_958.py` | `mutants_955`, `mutants_957` | no |
| `mutants_959.py` | `mutants_955`, `mutants_958` | yes |
| `mutants_962.py` | `mutants_955`, `mutants_959` | yes |

Only the three files that import a sibling and do not put their directory on the path die under `-I`: `mutants_956.py`,
`mutants_957.py` and `mutants_958.py` (`RESULTS-SHAS-962.md` has the runs).

## Limits
- The runs above are at 82a0a28f, the commit before this page.
- The crafted lines of PR4 are not arms. `PREDICTIONS-SHAS-963.md` gives each one's layout and distances, so a reader can
  build them again. A scale has no arm of its own, and these two are named, not closed. *(2026-12-17, row 964: closed at
  row 964 by arm A23, which tests every pair of distances the window allows; each of these two scales fails it.
  `RESULTS-SHAS-964.md` has the runs. Found by a non-author read of #160, its NOTE F2.)*
- The run without the stores still passes the four public clones as private stores. With no private store at all, the run
  exits 3 (UNMEASURED), as `RESULTS-SHAS-955.md` says.
- No workflow runs the census's selftest or the mutants. Each pin is run by the author, and a reader can run it again.
- The pin-before-change order is shown by commit ancestry only: the branch is pushed once, with all its commits.
  *(2026-12-17, row 964: the branch was pushed twice; the addendum below has the second push, 837cd4f3 and f22f3bcf.
  Found by a non-author read of #160's delta, its second NOTE.)*

## Addendum (2026-12-17): the store count (MED F1 of the read of #160)
A non-author read of #160 at 5cf5fdd6 found that the store count is 24, not 48. The predictions are the addendum on
`PREDICTIONS-SHAS-963.md`, pinned in 837cd4f3 before this page changed. The three `(48)` cells of the run table above now
read `(24)`, and no other cell changed. The table was generated again from the same runs. Each run printed the number of
arguments it passed for the stores, two per store, and the store count is now derived from that number.
- **PF1 HOLDS.** Each run printed 48. On 2026-12-17, 24 store directories hold a `.git`, and the run's argument list for
  them has 48 items, 24 of them `--private`.
- **PF2 HOLDS.** Between 5cf5fdd6 and the commit that adds this addendum, the files changed are `PREDICTIONS-SHAS-963.md`,
  with 0 removed words by `git diff --word-diff=porcelain`, and this page, with 3: the three `(48)` cells, each now `(24)`.
  Every other change is an insertion.
- **PF3 HOLDS.** Generated again, the run table equals the one this page had at 5cf5fdd6 except for the three cells.
- **PF4 HOLDS at 837cd4f3, before the push.** The tool, the six `mutants_*.py` files and `KNOWN-SHAS.tsv` are blob-equal
  to 5cf5fdd6's. With the stores, the census reads rc 0, TOKENS 1,920 and 0 + 0 unknown; the 4 new tokens are the pin's
  PUBLIC cites of 5cf5fdd6. Without the stores it reads 1,918. In both shapes the TSV rows outside `errata/shas/` equal
  5cf5fdd6's, row for row (1,749 and 1,747). Re-run on 2026-12-17, 5cf5fdd6 itself reads 1,916 and 1,914, rc 0.
- **Limits.** This page now cites 837cd4f3, a commit of this branch, so the census at the pushed head is the check for its
  rows; it is not on this page, because a page cannot cite its own head. These two commits are a second push of the
  branch, and their pin-before-change order is again shown by commit ancestry only. The PR body is not edited: the
  correction is a PR comment.
