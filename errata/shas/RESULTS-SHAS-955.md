# RESULTS — the sha census (row 955)

The census (`sha_census.py`, its header says what each class means) was run at jyh/vir#151's head ab1452b9 and at this branch's
head. Its predictions are `PREDICTIONS-SHAS-955.md`, pinned in this branch's first commit, before any mark was inserted.

## The run
`python3 errata/shas/sha_census.py --repo . --rev HEAD --public <clone> … --private <store> … --forge jyh/<repo> … --known
errata/shas/KNOWN-SHAS.tsv`, with four public clones and their fetched origin refs (jyh/vir, jyh/metaprl, jyh/x86lean,
jyh/libmojave); the same four, and the MetaPRL arm's clones on the author's machine, as private stores (existence only); and
`--forge` on the four repositories. A reader without the private stores can run it with `--public` alone: PUBLIC, MAPPED and
HASH reproduce, the rest read NOWHERE, and the run exits 3 (UNMEASURED). The PRIVATE/NOWHERE split is the author's.

| rev | files | tokens | PUBLIC | MAPPED | MARKED | HASH | PRIVATE (unknown) | FORGE | NOWHERE | rc |
|---|---|---|---|---|---|---|---|---|---|---|
| ab1452b9, the tool as pinned | 148 | 1,747 | 1,154 | 212 | 74 | 39 | 64 (64) | 0 | 204 | 1 |
| ab1452b9, the tool as corrected (below) | 148 | 1,747 | 1,154 | 212 | 69 | 39 | 64 (64) | 0 | 209 | 1 |
| this branch's head, outside `errata/shas/` | 149 | 1,749 | 1,155 | 212 | 94 | 39 | 40 (0) | 0 | 209 | 0 |

At the head this directory's own pages add 9 tokens, all PUBLIC. The writing-stamp census at the head: rc 0, 493 tokens,
0 unknown-flagged.

## The hand read of the 64 PRIVATE rows at ab1452b9
- **40 rows already had a mark in an erratum, or are the mark** (18 keys in `KNOWN-SHAS.tsv`): DECLARATIONS-MK, 26 rows
  (errata D-E5 names all eleven MetaPRL commits and the tools commit at its line 51); ERRATA-COMPILER's K7 note, 5 (the note says
  the commit has no public copy); ERRATA-PREDICTIONS P-E3, 5; predictions amend-6 and amend-10, 1 each (P-E3); the MetaPRL
  arm's L2 declarations, 1 (the new ERRATA-L2 row L2-E5); and one second cite on l4/RESULTS-10-METAPRL-FRAME.md:46, whose
  first cite on the same line now carries the mark.
- **24 rows had no mark; each now has a dated insertion** after the cite: FINDINGS:15; RESULTS-3:78; RESULTS-6:91; RESULTS-17,
  nine (lines 29, 165, 172, 275 twice, 288, 294, 296, 297, each "errata D-E5"); l3/RESULTS-8-METAPRL-FRAME:40;
  l4/RESULTS-10-METAPRL-FRAME, eleven (lines 46, 89, 92, 95, 104, 107, 108, 113, 125, 129, 131). Its line 98 cite needed none:
  "on no ref" already marks it.
- The six sites named in the read that opened this row: five are among the 24. The sixth, compiler/DECLARATIONS-MK.md:51, was
  already named by errata D-E5 (on master since #146).
- FORGE 0: the forge serves none of the PRIVATE tokens from any of the four repositories.

## The predictions, scored
- **PS1 (rc 0, 0 unknown at the head): FAILED on the first run, HOLDS at the head.** The first run read rc 1 with 1 unknown:
  the second cite on RESULTS-10-METAPRL-FRAME:46, which my one-insertion-per-line rule left 262 characters from the mark. It is
  a KNOWN row now.
- **PS2 (MARKED 100, PRIVATE 39, the rest unmoved): FAILED as worded.** Under the pinned tool the first run read MARKED 103 and
  NOWHERE 200: four 16-hex file hashes near the new marks read MARKED. That is a census defect (MARKED was assigned before any
  store was asked), now fixed: a MARKED token that is no commit in any store reads NOWHERE (arm A14, mutant M10). Under the
  corrected tool, ab1452b9 to the head: MARKED 69 + 24 + 1 = 94, PRIVATE 64 - 24 = 40, NOWHERE 209 unmoved, PUBLIC +1.
- **PS3 (tokens 1,747 to 1,748): FAILED.** 1,749: L2-E5 cites the declarations file by name, and the name holds a hex token
  (PUBLIC), besides the one sha I counted.
- **PS4 (stamp census rc 0): FAILED on the first run, HOLDS at the head.** The insertion after a tools cite on
  RESULTS-10-METAPRL-FRAME:125 put "2026-12-09" 21 characters after a quoted time, inside the stamp census's date window, so
  the time read as on 12-09 (LATER). The insertion moved to the end of that parenthesis.
- **PS5 (the red control, KNOWN emptied: rc 1, 39 unknown): FAILED by one.** rc 1 with 40: the KNOWN row added for PS1.

## The tool after the pin
Two changes, each in its own commit after the pin: the MARKED-to-NOWHERE fix above, and the selftest's fixtures (the public
commit and the all-digit commit are now chosen, not left to chance; before, A1's public prefix was all digits with probability
(10/16)^9, about 1 run in 68, and the all-digit commit could be the mapped one). At the
head: selftest 15 arms, 30 runs clean; `mutants_955.py` 10 of 10 killed, each failing exactly its pinned arms, 5 runs.

LIMITS: as printed by the tool. MARKED is a phrase near the token, not a check that the phrase is true. A KNOWN key is (file,
token), so a later unmarked cite of the same token in the same file would read KNOWN.
