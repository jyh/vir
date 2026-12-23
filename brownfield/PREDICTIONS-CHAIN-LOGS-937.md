# PREDICTIONS-CHAIN-LOGS-937 — STATUS-vir row 937: the `bf-0NN` placeholder
Pinned BEFORE tools/chain_logs.py's rule changes, on brownfield-layer at 71d6244e. No Lean. RESULTS-CHAIN-LOGS-935's Next: the
tool reads PREDICTIONS-T-LAYER:66's `logs/bf-0NN.log` as a citation of log 0, a number with no log, and that one reading made
CL7 and CL12 FALSE as worded. The census comes first, and this page chooses the remedy from it.

## The census, read before this pin (object-NEXT887/row937/shapes_937.py; red/shapes-before.out)
- **Axis 1, the row's population:** 360 declared chain files plus 58 RESULTS pages not among them, 418 files. Their `bf-`
  tokens are 3,497 digits-only, 3 with digits then a letter, 4 with a letter first and 6 bare `bf-`. The 3 digit-then-letter
  tokens are all `bf-0NN`: PREDICTIONS-T-LAYER:66 (chain 42, the only declared chain file with one) and RESULTS-CHAIN-LOGS-935:26
  and :49 (which quote it). Each is READ as 0.
- **Axis 2, another needle over another population:** `bf-\d+[A-Za-z_]` over all 890 *.md pages finds 5 hits: the 3 above,
  PREDICTIONS-CHAIN-LOGS-924:20 (`bf-0NN.log`, read as 0), and **PRICE-CARES-WHOLE-X86-WITNESS-REST:55, `footprint-bf-85x.out`,
  read as log 85**, a real log in chain 24's span. That PRICE page is in no chain, but 13 PRICE pages are, so a future
  chain that names it would give bf-85 a false citation.
- A letter-first token (`bf-N`, `bf-M`, `bf-A`) is read as nothing, under either rule.

## The remedy, chosen at this pin: the tool reads a placeholder as NOTHING
Row 937 offered two remedies: drop PREDICTIONS-T-LAYER from chain 42's first stage, or teach the tool the shape. Dropping the
page would fix the one live reading. It would also reverse row 935's declared choice, and it would leave the `bf-85x` shape to
misread the next chain that names its page. So the rule changes, and chain 42 stays as declared:
- `ONE` becomes `bf-(\d+)(?![0-9A-Za-z_])`. A digit run followed by a letter or `_` cites nothing. `RANGE` is unchanged: its
  first number must be followed by a separator, and no range in any declared file ends in a placeholder (the census).
- The docstring's RULE gains two lines, and a code comment marks `ONE`. Selftest L2 gains one clause: the fixture
  `logs/bf-0NN.log, bf-85x and bf-086` must read exactly {86}. The arm count stays 5.
- **Red first:** the L2 clause is added under the OLD `ONE` and run before the rule changes.

## What moves, predicted (the census of chain readers is row 935's; no reader was added since)
On the declared files, the rule changes exactly one citation: PREDICTIONS-T-LAYER:66's bf-0. That file then cites {26, 27, 28}
(it cites {0, 26, 27, 28} now, and line 66 cites {0, 27, 28}). Every stored run pinned at K ≤ 40 reads chains 1-40 only, so none
moves. The runs at K = 42 are row 935's: run_935 (CL1-CL13) and its control. **regen_935 does not run run_935**, so the chain
guard's `--regen` cannot see a move at K = 42. That is the blind spot this row closes: regen_937 adds run_935 (PH10).

| id | what | prediction |
|---|---|---|
| PH1 | RED FIRST: `chain_logs --selftest` with the L2 clause, OLD `ONE` | one `SELFTEST FAIL L2:` line, which reads [0, 85, 86]; then `SELFTEST FAIL: 4 of 5 arms`; rc 1 |
| PH2 | the rule: selftest, and a backward mutant | `SELFTEST PASS: 5 of 5 arms`. Mutant M1 (the old `ONE`, restored in memory) reds L2 only, and reads PREDICTIONS-T-LAYER.md as {0, 26, 27, 28}; the fixed tool reads {26, 27, 28} |
| PH3 | shapes_937 after the rule | axis 1 the same 418 files, token counts and 3 hits, each `not read`; axis 2 the 5 hits above, plus this page's own hits, each `not read` |
| PH4 | `chain_logs --chains 42` | byte-identical to row935/chain-logs-935.out (bf-0 is in no span, so no section moves) |
| PH5 | `census_928 --chains 42` | row935/census-935.out with five rewrites: line 1 `122 citations … (114 in another span, 8 in no span)` → `121 … (114 …, 7 in no span)`; chain 42's row `0 ·  1  0` → `0 ·  0  `; the `bf-0` NO SPAN line removed; the population line `7 distinct … : 0, 86, 304, 1063..1066` → `6 distinct … : 86, 304, 1063..1066`; `with a log 6, without 1` → `without 0`. `360 chain files` stays |
| PH6 | `chain_logs_at.py 42 --late --chains 42` | row935/late-42.out without `  LIMIT T's layer and BF5 over it: 0`, and with the count line `  6 logs taken in 3 chains; 0 numbers a LIMIT in 0 chains` |
| PH7 | unchanged at 42 | uncovered_924, headline_rows, shim_929 42 and census_928's selftest: each byte-identical to row 935's stored output |
| PH8 | run_935 as stored, against row935 | rc 1, last `run_935: rc 1`; files 10, same 6, differ 4: census-935.out, late-42.out, score-935.out, plants-935.out. score-935 moves 2 lines: `CL12  HOLDS (RECORDED FALSE)` and `score_935: 12 of 13 HOLD; DIFFERS from RECORDED`. CL7 stays FALSE: its `10 in no span` reads 7. plants-935 moves 3 lines: CL7's and CL12's plants find their old texts gone and read `flips - NOT AS NAMED`; last line `plants_935: 10 of 12 flip as named` |
| PH9 | regen_935 as stored, at the rule, before regen_937 exists | `regen_935: rc 0`, its fifteen summary lines equal to regen-935.out's. Its stdout differs only inside run_927's help.out block: one new hunk adds the two RULE lines, and the later hunks' right-hand line numbers move by 2. chain_guard: `--regen` rc 1, `--lines` rc 0 (`360 declared stage files, 0 changed since the scored sha 4a9626a6`) |
| PH10 | regen_937: regen_935's fifteen, then run_935 with its declared rc 1 | `regen_937: rc 0`. Through run_932 its lines are PH9's stdout's, then run_935's block is PH8's |
| PH11 | chain_guard at the commit that stores regen-937.out | `--lines` rc 0 (360 files, 0 changed since that commit), `--regen` EQUALS regen-937.out, rc 0 |
| PH12 | the guard now sees K = 42: the old `ONE` restored at a scratch worktree of PH11's commit | `--regen` rc 1. Nothing above run_935's block moves: run_935 reads rc 0, same 10, and the last line is `regen_937: rc 1` |
| PH13 | the blind spot, reproduced: the new `ONE` alone (docstring as pinned), at a scratch worktree before regen_937 | chain_guard `--regen` rc 0, EQUALS, while run_935 moves as PH8 says |

## What would show this page wrong
- A digit-then-letter token that the census missed in a declared file (a shape outside its character class). Then PH4, PH5
  and PH7 move in a place this page did not name.
- A stored reader at K ≤ 40 that reads the rule through a path the census did not list. regen_935's fifteen summary lines
  would then move (PH9).
- run_935's plants: a plant that depends on CL12 being FALSE in a way not traced here (PH8's three lines).
- The help.out diff: `diff`'s hunk boundaries may group the new lines differently from the one-hunk reading (PH9). That is a
  wording risk, and the scorer reads the hunk set from the bytes.

## LIMITS
The rule reads a placeholder by its shape, not its meaning: `bf-12a` meant as "log 12, part a" would also read as nothing.
None occurs (the census). `RANGE`'s second number is not guarded: `bf-26..2NN` would read as its first number only (the
range 26..2 is empty). A shape-based census cannot see a placeholder written as a real number (for example `bf-000`).
