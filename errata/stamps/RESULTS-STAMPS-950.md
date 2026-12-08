# RESULTS — the writing-stamp census (row 950), scored against PREDICTIONS-STAMPS-950 (pin 9c73dbc9)

**9 of 12 HOLD. ST4, ST7 and ST8 are FALSE as worded.** The census found the class beyond paper's three reads: 20 more
times of the class in vir's records, now ERRATA-PREDICTIONS P-E2 (7) and ERRATA-STAMPS S-E1 to S-E3 (13). No verdict, count or
order moves. The instrument is `stamp_census.py`, first committed at ac4aab03. The runs are in `row950/`: `census-ab5ce11b.out`
(rc 1, no KNOWN list), `census-ab5ce11b-known.out` (rc 0), `selftest.out`, `mutants.out` and `plant.out`.

## Scores
| id | verdict | evidence |
|---|---|---|
| ST1 | HOLDS | `FILES census=138 ls-tree=138 EQUAL`, in one run. |
| ST2 | HOLDS | amend-12, -14, -15, -18 and -19 read LATER at exactly the pinned gaps: +6:00, +7:31, +20:37, +23:54 and +32:32. |
| ST3 | HOLDS | amend-16's "~19:3x" reads OK against dec0cdd. P-E1 bounds it by a post, and the census reads no posts. |
| ST4 | **FALSE** | 8 more tokens in `predictions/` read LATER, and 1 reads AUTHOR-ONLY. amend-1 to -6's first-line stamps and amend-3:4's time for e2fc1f4 are new findings (P-E2). amend-21:13's "09:11" is read on a plan date, 11-08, that stands on the line. It is mojave's post of 11-06 09:11:06, so it is not a finding. amend-13's "~17:4x" reads AUTHOR-ONLY: dc44f150's author time is 17:38:58 and its committer time is 17:41:58, the time P-E1 cites. That is an amend, not a finding. |
| ST5 | HOLDS | I-E1's two read LATER at +18:31 and +2:23:36. The other `inputs/` token reads OK. |
| ST6 | HOLDS | DECLARATIONS-MK.md:186 reads AUTHOR-ONLY, +0:38 over 7f70bd53's author time and before its committer time. |
| ST7 | **FALSE** as worded | DECLARATIONS-MK.md:96–97 (20:51, 21:15, 21:33, 20:51) read LATER on their commit's date, 11-27. They are the S1 posts of 11-25 (D-E4's @111,482,986 and @111,488,978). The gap is 10 to 11 h, under the 12 h DAY? line. None is a finding, and paper's twenty-file read stands. |
| ST8 | **FALSE** as worded | The census reads 18 LATER tokens in the families paper has not read for this class, over the 15 forecast. By hand, 13 are findings (S-E1 to S-E3). The other 5 are not stamps: 4 quoted times in ERRATA-PREDICTIONS:8 and FINDINGS:36's 12-03 time, whose date is beyond the window. RESULTS-1 to -6 hold 10 of the 13 findings, more than any other family, so the second half holds. |
| ST9 | HOLDS | 11 of 11 as pinned. A12 was added after the pin (below), and the selftest now reads 12 of 12. |
| ST10 | HOLDS | 8 of 8 mutants fail exactly their predicted arms. After the pin, `noplus` was added and fails A12. `noguard` now also fails A12, which carries a `+`. The run now reads 9 of 9. |
| ST11 | HOLDS | Clean clone at ab5ce11b with KNOWN: rc 0. One planted commit (a stamp of 11:3x PST in RESULTS-18, committed at 10:00 PST) gives rc 1, and its row is the only unknown one. |
| ST12 | HOLDS | All 21 LATER or AUTHOR-ONLY tokens in `predictions/`, `inputs/` and `DECLARATIONS-*.md` (23 with the two DAY? rows at DECLARATIONS-MK:200 and :203) read SAME on both axes. |

## Every flagged row, read by hand (`KNOWN-STAMPS.tsv` holds each label)
- **28 findings** (LATER, except D-E3): P-E1 5 · I-E1 2 · D-E3 1, already in errata; P-E2 7 · S-E1 11 · S-E2 1 · S-E3 1, new.
- **18 not findings**, in five shapes:
  - **Amends (8).** An AUTHOR-ONLY row is a commit amended after its author time: RESULTS-17 ×3, RESULTS-6 ×2,
    l1/STAGE-L1-LEAN, OBJECT-L1 and amend-13. In each, the committer time follows the reading.
  - **Two days earlier, read on the commit date (4).** DECLARATIONS-MK's S1 times (11-25, in an 11-27 commit).
  - **A quoted time in an erratum (4).** ERRATA-PREDICTIONS:8, read on the erratum's own commit date.
  - **A plan date nearest the token (1).** amend-21.
  - **A date beyond the window (1).** FINDINGS:36.
- **23 DAY? rows.** These do not set the rc. Each is a time on an earlier day, cited: ERRATA-PREDICTIONS:8 ×11,
  l4/RESULTS-10-METAPRL-FRAME ×5, RESULTS-9 ×2, DECLARATIONS-MK ×2, FINDINGS:23, RESULTS-10:140 and STAGE-S2:158.

## What the census shows beyond the predictions
1. **The class is the estimated stamp.** 27 of the 28 findings are `HH:Mx` estimates, and the other is D-E3's "about 10:50", a
   copied estimate. Of the 311 tokens, 27 of 55 `HH:Mx` tokens are findings, 1 of 175 minute times, and 0 of 81 times with
   seconds. A time with seconds is copied from a log or a post.
2. **The night of 2026-11-01 holds 20 of the 28.** In the commits made between 00:00 and 03:59 that night, all 20 `HH:Mx`
   stamps read LATER, by 2 min 22 s to 2 h 55 min 21 s. All 6 times with seconds read OK. The stamps run ahead of the commits and of vir's own posts
   (ERRATA-STAMPS S-E1's table), so none of them is the time of writing.
3. **AUTHOR-ONLY cannot be decided from git.** D-E3's commit was rewritten before its first push, so its author time is the
   writing time and the row is a finding. The other 8 are amends, where the committer time is the bound. The KNOWN list
   records which is which, and the census prints both times on every row.
4. **The DAY? reading names only the previous day, so it cannot date a time from two days before.** DECLARATIONS-MK:96–97's
   11-25 times read 10 to 11 h after their 11-27 commit, under the 12 h line. The gate therefore rests on the KNOWN list, not on
   the DAY? line. Every new flagged row is read by hand.

## Changes after the pin, each shown to move nothing at ab5ce11b
- **The guard refuses a `+` before a token**, so a signed gap such as `+0:38` is a duration, not a time. Selftest arm A12 and
  mutant `noplus` were added. ab5ce11b has no `+`-prefixed token (`git grep` reads 0).
- **The context column has its tabs replaced**, so it matches the KNOWN list's.
- The ab5ce11b census before these changes and after them differs only in the `known` column (a `cut` diff of every other
  column is empty).

## Limits, printed with every run
The census reads git only, so a stamp bounded by a bus post (P-E1's amend-16) reads OK. It reads `.md` files only. It does not
read a range end that follows an ASCII `-`. An MM-DD that is not a date can give a wrong date. What would show the census
wrong is a time later than its commit that it reads OK.

## Slip
One Bash call fed an empty heredoc to `python3`. The fleet's guard refused it, and nothing ran. The edit it stood in for was
made with Edit.

## Addendum 1 (2026-12-08): the census at this branch's head
- **My own erratum misread first.** ERRATA-STAMPS quoted 7 times with their date on another line. At 356162fc the census read 4 of
  them (S-E2) as LATER and 3 (S-E3) as DAY?, each on the erratum's own date. Each quoted time now has its date on its own line
  (ee1023cd, 2d2f0307). The census is line-shaped, so an erratum that quotes a time puts the date on the same line.
- **#146's ERRATA-DECLARATIONS, merged at 29aff9d7,** quotes four 11-28 times in D-E3. The census reads them as LATER on the
  erratum's own date. Each one was read by hand and labelled NOT-A-FINDING (`row950/known_950.py`, HEAD_HAND).
- **The census's own pages** (this file and its predictions) are labelled by their path prefix. Their worked examples are
  times on other days.
- At this head the census reads **rc 0 with the KNOWN list** (`row950/census-head.out`), which states the rev.
