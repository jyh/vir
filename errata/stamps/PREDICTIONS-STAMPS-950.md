# PREDICTIONS — the writing-stamp census (row 950), pinned before the tool exists

Pinned 2026-12-08 on branch row950, off master ab5ce11b, before `errata/stamps/stamp_census.py` is written or run. The census reads
the stamp class that paper's non-author reads (O88) found one family at a time: ERRATA-PREDICTIONS P-E1 (six stamps in the frozen
predictions files), ERRATA-DECLARATIONS D-E3 and ERRATA-INPUTS I-E1 (both on jyh/vir#146, open at this pin). A stamp read as
later than the commit that first carries it cannot be a time of writing. Findings become errata entries. No file is edited.

What was measured before this pin: `row950/survey950.py` (shapes only, no commit is read) over the 138 tracked `.md` at ab5ce11b.
It finds 318 time-shaped tokens (`row950/survey-before.out`). No token has been compared with a commit.

## The instrument, as it will be built
- **Population.** Every tracked `.md` at the census rev. Each file gets a count line, and a file with no token reads 0, never
  omitted. A token is `H:MM`, `HH:MM`, `HH:Mx` or `HH:MM:SS` with hour < 24 and minute < 60. It may not be preceded by a digit,
  letter, `:`, `.`, `-`, `_` or `/`, so a file:line citation such as `RESULTS-16:39` or `S2:63` is not a time. It may not be
  followed by a digit.
- **Earliest reading.** `HH:Mx` reads as HH:M0:00 and `HH:MM` as HH:MM:00. The zone is PST, PDT or UTC (`Z`) when written,
  otherwise America/Los_Angeles; on the night the clocks fell back (11-01) the earlier instant is used. The date is the nearest
  explicit date on the line (`YYYY-MM-DD` or `MM-DD` with month 10 to 12), within 40 characters before or 25 after the token.
  Otherwise it is the local date of the commit.
- **The commit that carries it.** Two axes. (1) `git blame --porcelain` at the rev, plain, with no -M or -C; it can only name a
  later commit. (2) The oldest commit in the file's history (`git log --follow -S`) that adds the token with up to 12 characters
  on each side. The bound is the earlier of the two. When the axes name different commits, the line says AXES-DIFFER.
- **Verdicts.** LATER: the reading is after the bound's committer time. AUTHOR-ONLY: after the author time but not after the
  committer time (an amend or a rewrite moved the committer date). DAY?: no explicit date and a gap over 12 h, so a time on the
  day before is the likelier reading. OK: everything else.
- **Exit.** rc 1 when a LATER or AUTHOR-ONLY row is not in `KNOWN-STAMPS.tsv` (each row there names its erratum), rc 0 otherwise,
  and rc 2 when the instrument cannot read its population.

## Predictions
| id | prediction |
|---|---|
| ST1 | The census's file count equals `git ls-tree -r --name-only <rev>`'s `.md` count, both printed in the same run. |
| ST2 | P-E1's five commit-bounded stamps read LATER, each against its file's pin commit, with these gaps: amend-12 +6:00, amend-14 +7:31, amend-15 +20:37, amend-18 +23:54, amend-19 +32:32. |
| ST3 | amend-16's "Drafted 2026-11-02 ~19:3x" reads OK against its pin commit dec0cdd (11-03). The census does not read bus posts, so it misses the case P-E1 bounds by a post. This is a stated limit. |
| ST4 | No other token in `predictions/` reads LATER or AUTHOR-ONLY. That includes the four stamps P-E1 found in agreement (amend-13, -17, -20, -21). |
| ST5 | I-E1's two stamps read LATER: router-inputs.md:65 "00:4x" vs cbd38b26 +18:31, and program2-inputs.md:5 "02:1x" vs a7cf800d +2:23:36 (02:10 PST is 10:10 UTC; the commit is 07:46:24 UTC). No other token in `inputs/` is flagged. |
| ST6 | D-E3's "about 10:50 PST" (compiler/DECLARATIONS-MK.md:186) reads AUTHOR-ONLY, not LATER. It is +0:38 over 7f70bd53's author time and before its committer time, 12:19:44, which is the rewrite's. |
| ST7 | No other token in a `DECLARATIONS-*.md` reads LATER or AUTHOR-ONLY. paper read all twenty files. |
| ST8 | A forecast for the families paper has not read for this class (every other `.md`): at least 1 and at most 15 LATER tokens, and RESULTS-1 to -6 (the first week) hold more of them than any other family. |
| ST9 | `--selftest` passes 11 of 11 arms on a scratch repo with set dates: A1 `~12:1x` at 12:04 LATER · A2 `12:05` at 12:05:30 OK · A3 `12:15` with author 12:00 and committer 12:30 AUTHOR-ONLY · A4 `2026-11-01 23:55` at 11-02 00:10 OK · A5 `23:55` at 11-02 00:10 DAY? · A6 `01:35` at 11-01 01:40 PDT OK · A7 `RESULTS-16:39` and `S2:63`, no token · A8 a stamp added at C1 and its line edited at C2, LATER only by axis 2, with AXES-DIFFER · A9 `11:50` at 12:00 OK · A10 `02:15` at 11-01 01:50 PST LATER · A11 `20:30 UTC` at 12:35 PST OK. |
| ST10 | Eight mutants, each applied by a sed line that must change the file, each fail exactly the arms named. `nodecade` fails A1. `latest` (read a token at its last second) fails A2. `authorbound` (LATER judged against the author time) fails A3. `nodate` fails A4. `nodst` (-0800 throughout) fails A6. `noaxis2` fails A8. `noguard` (the preceding-character guard dropped) fails A7. `noutc` fails A11. |
| ST11 | Red first on the real record: a scratch clone of ab5ce11b plus one planted commit that adds a later stamp to a RESULTS file reads rc 1 and names the plant. The same clone without the plant, given a KNOWN list holding the findings, reads rc 0. |
| ST12 | For every flagged token in `predictions/`, `inputs/` and `DECLARATIONS-*.md`, the two axes name the same commit. Those files are frozen. |
