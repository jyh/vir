# PREDICTIONS — the sha census (row 955), pinned before any mark is inserted

Pinned 2026-12-09 on branch row955, off jyh/vir#151's head ab1452b9, before any file outside `errata/shas/` is edited. The row
comes from a non-author read of #151 (its NOTE 1): commit cites outside #151's five sites that name commits no public reader can
open, with nothing saying so. The census finds that class in every tracked `.md` file at a rev.

**Not pinned before the tool, and said so.** `errata/shas/sha_census.py` was built and run before this file: four scratch drafts
at ab1452b9, then the tool as committed with this file. Its selftest (14 arms) and its mutants (`mutants_955.py`, 9 of 9 killed,
each failing exactly its pinned arms) ran before this pin too. So the counts in the next section are measurements, not
predictions. The predictions are about the change that follows this pin.

## What was measured at ab1452b9 (before this pin)
The census with four public clones (jyh/vir, jyh/metaprl, jyh/x86lean, jyh/libmojave, by their fetched origin refs), the same
four as private stores, the MetaPRL arm's clones on the author's machine as private stores (existence only), and `--forge` on
the four repositories: 148 files, 1,747 tokens, 714 distinct. PUBLIC 1,154 · MAPPED 212 · MARKED 74 · HASH 39 · PRIVATE 64 ·
FORGE 0 · NOWHERE 204; rc 1 (64 PRIVATE, none known). The 64, by remedy:
- **Already marked by an erratum (39 rows, to `KNOWN-SHAS.tsv`):** compiler/DECLARATIONS-MK.md, 26 rows (eleven MetaPRL
  commits and the vir-arm-tools commit at its line 51; ERRATA-DECLARATIONS D-E5 names each); errata/ERRATA-COMPILER.md, 5 (the
  router-concrete commit: the K7 note is the mark); errata/ERRATA-PREDICTIONS.md, 5 (P-E3 is the mark); predictions amend-6 and
  amend-10, 1 each (P-E3); l2/DECLARATIONS-METAPRL-73bd3ac0d.md, 1 (the MetaPRL arm's own file; a new ERRATA-L2 row, L2-E5,
  marks it).
- **Unmarked (25 rows, a dated insertion after the token):** FINDINGS.md 1, RESULTS-3.md 1, RESULTS-6.md 1, RESULTS-17.md 9,
  l3/RESULTS-8-METAPRL-FRAME.md 1, l4/RESULTS-10-METAPRL-FRAME.md 12.

## Predictions for the change
PS2 and PS3 count the census TSV's rows whose file is outside `errata/shas/` (this directory's own pages cite shas too; PS1
covers them).
- **PS1.** After the insertions, L2-E5 and KNOWN-SHAS.tsv, the census at the branch head reads rc 0 with 0 unknown PRIVATE rows,
  this directory's pages included.
- **PS2.** The 25 inserted rows read MARKED, so MARKED is 74 + 25 + 1 = 100 (L2-E5's own cite of the sha is one more marked
  row), PRIVATE is 39, and PUBLIC 1,154, MAPPED 212, HASH 39 and NOWHERE 204 do not move.
- **PS3.** Each insertion adds no token the census reads: TOKENS goes from 1,747 to 1,748 (L2-E5's one cite).
- **PS4.** The writing-stamp census (`errata/stamps/stamp_census.py`) at the branch head reads rc 0 with 0 unknown-flagged; the
  new files carry no time of day.
- **PS5.** A red control: the census at the head with `KNOWN-SHAS.tsv` emptied reads rc 1 with exactly 39 unknown PRIVATE rows.
