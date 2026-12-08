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

## RESULTS (2026-12-08, the 244th head; appended below the predictions commit 1be977d6, nothing above this heading edited)
Instrument: `harness/count.py --arm w8` at master 8e51c03f (blob 01faa59e3dca; selftest ARM27 is its fixture test), run on this
repository; R3 on a scratch clone. Every reading rc 0; each prefix prints three rows.

| id | verdict | reading |
|---|---|---|
| R1 | **HOLDS** | `W8.defsEdited` 0 on each of `l1/VIRL1` · `l2/VIRL2` · `l3/VIRL3` · `l4/VIRL4` over 4017931..fd80ca4e; `thmEdited` 0 and `newFiles` 0 on each (BESIDE). The twelve rows are `l5/out/counts-lv1.tsv`, written by the command in its section below; a second run, prefix by prefix, compares EQUAL to it byte for byte |
| R2 | **HOLDS** | `git log fd80ca4e..060f5d3` over the four prefixes: 0 commits. The readings at EXT 060f5d3 compare EQUAL (cmp) to R1's, prefix by prefix. So the choice between fd80ca4e and 060f5d3 cannot change LV1 |
| R3 | **HOLDS** | The plant, in a clone at fd80ca4e: one line of `l2/VIRL2/Adequacy2.lean`, `def Φ₂o : Dom₂ →o Dom₂ := ⟨Φ₂, Φ₂_cont.monotone⟩` → `… := id <| ⟨Φ₂, Φ₂_cont.monotone⟩` (+1 −1, chosen by script: the first one-line `def` in a file present at both shas). `l2/VIRL2` reads `W8.defsEdited` 1, `MEASURED:Φ₂o`; `l1`, `l3`, `l4` read 0 as in R1. The arm sees an in-place edit at this window, so R1's zeros are not a blind instrument's |
| R4 | **HOLDS** | `W8.defsEdited` 0 (and `thmEdited` 0, `newFiles` 0) on `l1/VIRL1` · `l2/VIRL2` · `l3/VIRL3` over 4017931..859bce8. 859bce8 is an ancestor of master |
| R5 | reported, BESIDE | Over 4017931..8e51c03f: `l1` 0 · `l3` 0 (newFiles 1: `TraceSeq.lean`, 40456d34, 2026-12-03, a later n-call bound) · `l4` 0 · **`l2` 12** (thmEdited 15, newFiles 3). The twelve: RT, IndexFault, BTy, Const, Op, Const.ty, Op.args, Op.res, opStep, HasTypeA₂, HasType₂, TripleIF. All twelve come from one commit, cec2727f (2026-11-30, the modint layer, OBJECT-MODINT), the only commit after 060f5d3 that changes `l2/VIRL2` |

## What it says
- **The Lean L5-closed sha is fd80ca4e, and LV1 (Lean) HOLDS there, no longer provisional.** L5's construction edited no
  definition of L1–L4.
- **L2 was edited in place later, by another layer, and L5 does not build against that edit.** The modint layer changed twelve L2
  definitions on 2026-11-30; L5 closed on 2026-11-14. Its erratum, ERRATA-MODINT E1, re-pinned `l5` (with `deflate`, `l3`, `l4`,
  `k5`, `k7`) to the pre-layer sha 859bce8, and R4 reads L1–L3 at that sha unedited since L4 closed. On master's first-parent
  history the layer and the re-pin arrive together, in the merge of #115 (bba97146), so no master commit has `l5` building against
  the edited L2. That edit belongs to the modint layer's record (OBJECT-MODINT, ERRATA-MODINT), not to L5's.

## Limits, beside the verdicts
- `l5/out/counts-lv1.tsv` has no `harness/reproduce.sh` row yet. It is owed in the next harness pull request; until then the
  count is reproduced by the command below, from the repository alone.
- W8 compares declaration texts at two shas (comments stripped, whitespace folded), so a definition edited and restored inside the
  window reads 0. A declaration block runs from one `theorem`/`lemma`/`def`/`structure`/`inductive`/`instance`/`abbrev` to the
  next, so a change above a file's first such keyword (its imports, `open`, `variable`, `set_option` lines) is in no block and
  reads 0. R2's empty log covers the tail of the window only. *(2026-12-08, O88: the header-line blind spot has no instance
  here: `git diff --name-only 4017931 fd80ca4e` over the 57 `.lean` files under the four prefixes reads 0 files, so no header
  line changed either. Control: 14 other files under `l1/`..`l4/` changed in the window.)*
- *(2026-12-08, O88, placed here because nothing above the RESULTS heading is edited: the list of l5 commits after fd80ca4e
  under "Measured before this file was written" names seven; it omits b1ec2b1d (2026-11-23, `axiom_gate`'s four shapes),
  which changes `l5/logged-build.sh` by one line, as it changes every project's, and no `VIRL5` file.)*
- LV1's MetaPRL cell is not re-read here; it was read at the arm's own pin (RESULTS-13).

## The command (writes `l5/out/counts-lv1.tsv`, run from the repository root)
```
for p in l1:VIRL1 l2:VIRL2 l3:VIRL3 l4:VIRL4; do d=${p%%:*}; python3 harness/count.py --arm w8 --base 4017931 --ext fd80ca4e \
  --prefix $d/${p##*:} . | sed "s/<TAB>W8\./<TAB>LV1.$d.W8./"; done > l5/out/counts-lv1.tsv
```
(`<TAB>` is one tab character; the form is `l4/out/counts-q1.tsv`'s row in `harness/reproduce.sh`.)
