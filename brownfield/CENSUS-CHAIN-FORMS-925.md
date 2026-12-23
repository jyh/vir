# CENSUS-CHAIN-FORMS-925 — STATUS-vir row 925: the citation forms and ownership shapes of chain_logs, censused
Pinned at 8a4a5fdb (PREDICTIONS-CHAIN-FORMS-925). No Lean. **No tool change:** tools/chain_logs.py is imported, never edited.
Outputs and scripts in object-NEXT887/row925/ (run_925.sh regenerates every figure below byte for byte; forms_925.py the
census; extra_925.py four readings written AFTER the census ran, declared below; score_925.py; plants_925.py).

**7 of 9 HOLD, 2 FALSE (FC7, FC9).** score_925.py derives each verdict from census-925.out's bytes and exits 0 iff it
reproduces the table below; plants_925: 3 of 3 plants move exactly their prediction. Controls at the run: selftest 4 of 4 (the
pieces lose nothing in 280 files; R0 equals the tool on 26 chains and reproduces the seven stored runs byte for byte); mutants
M1 and M2 red one arm each.

## The population (26 chains, 280 files, 10,212 lines)
- **COMMA:** 24 lines, 39 items; 34 PLAUSIBLE, 5 REJECTED. **By hand, 4 of the 5 REJECTED are logs:** RESULTS-HARDENED-FJ-3:21-24
  write `bf-507, 508r` (… 514r), the `r` marking the red (bf-508, 510, 512, 514: attempts/…MutB.lean, `saltbuild EXIT=1`);
  the word guard read the `r` as a word. The fifth (TARGET-B4:36, `bf-070 to bf-075, 6 builds`) is rightly rejected. Every
  PLAUSIBLE item is a log by hand.
- **SLASH:** 3 lines, 3 items, all PLAUSIBLE, all logs by hand: DN-S3:60 `bf-956/957`, STMT-ID:4 `bf-302/303`, TYPED-PROBE:82
  `bf-058/059` (inside its Addendum 2).
- **NEXT:** 35 `Next` labels (bold, or opening a line) in 35 files, 2 citing a log (SUDO-P1-CV:39, SUDO-P1-X86:40, the two known); 51 pieces under a
  `Next` heading, none citing.
- **ADD:** 596 pieces in addendum sections of 36 files, 98 citing a log; 5 bold-paragraph and 2 inline pieces, none citing.
- **The words outside the shapes (a second axis):** `next` in 6 body lines that cite a log (2 mid-line `Next:` labels the
  detector missed, UPJ-2:25 and VJ-2:28, both citing only BEFORE the label; 4 prose); an addendum named in 153 body lines.
  Read as tier 2 too (extra_925 E2), **they move nothing** beyond R34 or R234.

## What each reading moves (against R0, the tool)
| reading | chains | moves (the module each log built) |
|---|---|---|
| R1 COMMA | 2 | bf-855 UNCITED → c-ares whole `size + witness` (WholeRunsProbe); bf-216 UNCITED → crc32 `srcInRange over eCv'` (SrcTyped) |
| R2 SLASH | 1 | bf-059 land → **stage A** (TypedLand, land's own module), from TYPED-PROBE's Addendum 2: the ADD shape, made worse |
| R3 NEXT | 1 | sudo p1: bf-404 0b → 1 (TypedUp), bf-405 0b → 2 (EnvUp, TransferUp), bf-410/411 4 → item 5 (Item5X86Up, its mutant) |
| R4 ADD | 2 | the probes: bf-056/058 stage A → land (TypedLandMut, TypedLand); bf-060 land → autoImplicit off (StatementAudit113); bf-063/064 land → u32_add concrete (the 42-file library build); sudo D6: bf-277 0b → 2 (StaticsUvMutL), from D6-CV's ADDENDUM "the rule, read from bf-273 and bf-277" |
| R34 | 3 | R3's and R4's, together |
| R234 (E1) | 3 | **exactly R34:** under the tier, SLASH moves nothing |
| RALL | 5 | R34's, R1's two, and bf-221/224/225 crc32 `env + generic stage 3` → `srcInRange` (EnvCv + SrcTyped: ENV's Addendum 1 claims them, SRC-A:15's list names them; "these builds belong to both", row 923) |
No reading REFUSES a chain; R3, R4 and R34 leave every chain's totals as at R0. **T2-ONLY:** under R4, 36 logs (c-ares whole
21, sudo B1 5, W twin 6, crc32 221/224/225, the probes bf-061) are owned through an addendum alone; a reading that EXCLUDED
addenda would make each UNCITED. So the shape is read as a TIER, never as an exclusion. bf-061 (row 520's X86Live, cited only by
TYPED-PROBE-B's Addendum 2) stays at stage B under every reading: no later stage's file cites it.

**Stored runs** (extra_925 E3, by difflib): R1 moves all seven run_9xx outputs (chain 3, c-ares whole, is in every K ≥ 3: −3 +2
lines at K = 3); R4 moves run_922, run_923, run_924 (D6 is chain 18); R2 and R3 move run_924 only. forms_925's own section D
counts lines by position, so a shift is counted on every later line (R1: 14 … 333); its SAME/MOVES verdicts are the same as
E3's. price917/chain-logs.out (no run script) is byte-identical to run_916's (cmp), so it moves exactly as run_916.

## Scores
| id | prediction | measured | verdict |
|---|---|---|---|
| FC1 | SRC-A:15: 7 items, 14 numbers, all PLAUSIBLE | as predicted | HOLDS |
| FC2 | no SLASH item names bf-219 or bf-223 | 957, 303, 059 | HOLDS |
| FC3 | R1: chain 23 54/3/0, bf-216 → srcInRange (10 → 11), nothing else in chain 23 | as predicted | HOLDS |
| FC4 | R2: chain 23 keeps bf-219, 223, 228 UNCITED | chain 23 does not move | HOLDS |
| FC5 | R3: chain 25 1·3·1·2·1·2·2 | as predicted | HOLDS |
| FC6 | R4: chain 24 2·3·4·0·16·1·3·0·2·3 | as predicted | HOLDS |
| FC7 | R34: FC5 and FC6, and 0 logs T2-ONLY in chains 24 and 25 | figures as predicted; chain 24 has bf-061 T2-ONLY | **FALSE** |
| FC8 | R3, R4 never change a chain's totals; no REFUSED | as predicted | HOLDS |
| FC9 | run_916 … run_922 SAME under every reading; R1 moves run_923/924; R3, R4 move run_924 | R1 moves all seven (chain 3); R4 moves run_922 (chain 18) | **FALSE** |

## The decision (the pin's rule, applied)
- **COMMA → a printed LIMIT.** Clause (a) fails: the mechanical class rejects 4 items that are logs (`508r`). Clause (b) holds
  (R1 clears bf-855 and bf-216). A class that admits a one-letter suffix after the number would agree with the hand reading on
  all 39 items; it was seen only after the census, so it is a hypothesis for a fresh pin, not a decision here.
- **SLASH → OPT-IN by the rule, with a finding against the rule.** (a) holds (3 of 3 logs) and (b) holds (R2 moves bf-059). But
  that one move is WRONG (land's own TypedLand build into stage A), and under the tier SLASH moves nothing (R234 = R34). The
  pin's clause for the forms asked whether a move happens, not whether it is right (the shapes' clause asked both): a defect in
  the pin. **Recommendation for the tool row:** do not build SLASH; print it as a LIMIT with its census (3 lines, all inert
  under the tier). That departs from the pinned outcome and is that row's pin to decide, not this row's.
- **NEXT → an OPT-IN tier.** All 4 moves are forward pointers, each to the stage whose module the log built; none takes a
  stage's own log away.
- **ADD → an OPT-IN tier, never an exclusion.** All 6 moves leave the earlier stage's correction addendum for a later stage's
  body (by module: land's mutant and build, the row-522 audit, the 42-file library builds, a STATICS mutant); none is the
  earlier stage's own. bf-063/064 land at u32_add concrete (row 521), not autoImplicit off (row 522): TARGET-B4:36's `bf-062 to
  bf-075` range is the earliest tier-1 citer. That is the earliest-stage rule over an interleaved range, a LIMIT the tier does
  not change.
- The tool change (`--tiers next,add`, its own selftest arm, every stored run pinned at the default) is a new row.

## LIMITS
Only `bf-`-anchored shapes are read: a number without its prefix, or named only in a Lean comment (bf-219, 223, 228), is
invisible to every reading. The PLAUSIBLE class is mechanical; the page's hand reading is of the 39 items and the 16 moved
logs, not of the other citing addendum pieces (98 in all), which move nothing. extra_925's four readings were written after the census ran and
are not scored.
