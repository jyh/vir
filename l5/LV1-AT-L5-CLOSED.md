# LV1 (Lean) at the L5-closed sha: the sha named, then the re-read (O95, amend-24)

Written 2026-12-07 (PST) by the 244th vir head, on branch row900 cut from master 8e51c03f, BEFORE any of the readings below was
taken. It answers a non-author read of RESULTS-13 (NOTE 4, :25 and :52): LV1 (Lean) has read "provisional until a Lean L5-closed
sha is named" since 2026-11-14, and none was named. This file names it, predicts the re-read, and is committed alone first; the
readings are appended below it in a later commit. Nothing above the RESULTS heading is edited after this commit.

## The rule that names the sha (a declaration, written before the readings)
- **Lean L5-closed sha := the newest commit on master's ancestry that changes a file under `l5/VIRL5`.** `l5/VIRL5` holds L5's
  library, its metatheory and both programs (DEFLATE's `safety₅`/`correct₅`, `Router5`); every L5 row of RESULTS-13 scores a
  `VIRL5` module or an instrument that reads one. This is the L4 test's form (l5/DECLARATIONS-LEAN.md:9: L4-closed 4017931 because
  `git log 4017931..caf23c0 -- l4/VIRL4` reads 0 commits).
- **Measured before this file was written:** that commit is **fd80ca4e** (2026-11-14 08:21 -0800, "EmbedTriple5 + Router5"), an
  ancestor of master; `git log 060f5d3..8e51c03f -- l5/VIRL5` reads 0 commits.
- The l5 commits after fd80ca4e change no `VIRL5` file: two instruments (`Lv9.lean` 9a573c1a, `Lv10.lean` c7410f3f), the audit
  control (54e650c2), the lakefile's re-pin (343a54bb, ERRATA-MODINT E1) and closed witnesses with their reds under `l5/probes/`
  and `l5/mutants/` (9886eeaf, 5ba7ccdc, 9173fce6).
- The alternative, 060f5d3 (the provisional reading's EXT, a descendant of fd80ca4e committed the same morning), is declined because it is a scores commit,
  not the library's. R2 below says whether the choice can change the reading.

## Predictions (each is read by the command beside it; none was run before this commit)
| id | prediction | read by |
|---|---|---|
| R1 | **LV1 (Lean) HOLDS at the L5-closed sha:** `W8.defsEdited` = 0 on each of `l1/VIRL1`, `l2/VIRL2`, `l3/VIRL3`, `l4/VIRL4` | `count.py --arm w8 --base 4017931 --ext fd80ca4e --prefix lN/VIRLN`, N = 1..4 |
| R2 | The window's tail changes nothing LV1 reads: `git log fd80ca4e..060f5d3` over the four prefixes reads 0 commits, so each of R1's twelve W8 rows (three per prefix) equals its row at EXT 060f5d3 | git log; the same count.py at EXT 060f5d3 |
| R3 | **A plant reaches the axis:** in a scratch clone at fd80ca4e, one commit that changes the body of ONE definition in one `l2/VIRL2` file makes the R1 reading of `l2/VIRL2` read `W8.defsEdited` = 1, naming that definition; the other three prefixes read as in R1 | count.py on the clone; the edit by script, its diff kept |
| R4 | **What L5 builds against today is unedited:** master's `l5/lakefile.toml` takes `l3` (and through it `l2`, `l1`) at 859bce8; `W8.defsEdited` = 0 on `l1/VIRL1`, `l2/VIRL2`, `l3/VIRL3` at BASE 4017931, EXT 859bce8 | count.py at EXT 859bce8 |
| R5 | BESIDE, no direction predicted and not LV1: the same reading at EXT master 8e51c03f, over all four prefixes, with the commits that changed each prefix after 060f5d3 listed by `git log` | count.py at EXT 8e51c03f; git log |

What would show this wrong: an R1 row above 0 (LV1 FALSIFIED at the close, by the named definition); R2 non-zero (the provisional
reading was not at a closed state); R3 reading 0 (the arm cannot see an in-place edit, so R1's zeros would be a false zero).
