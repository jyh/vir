# RESULTS-CHAIN-LOGS-931 — STATUS-vir row 931: chain_logs over bf-652..659
Scored against PREDICTIONS-CHAIN-LOGS-931 (pin 4103032f, committed before chain 38 was declared). No Lean. Reproduce from
brownfield/: the red is object-NEXT887/row931/red/ (run_930 with its sources as at the pin); then
`bash object-NEXT887/row931/regen_931.sh SCRATCH` (regen-931.out) and `bash object-NEXT887/row931/run_931.sh OUT`, and
`diff -r object-NEXT887/row931 OUT` shows only the sources. score_931 reads the bytes; plants_931 shows each verdict can fail.

## Verdicts: 12 of 12 HOLD (score_931 `12 of 12 HOLD; reproduces RECORDED`; plants_931 11 of 11 flip as named)
| id | verdict | reading |
|---|---|---|
| CL1 | HOLDS | `chain_logs --chains 38`: no REFUSED, 38 sections; no WIDE, REFUSED or OWNED BY line in chain 38's section; with it cut, byte-identical to row930/chain-logs-930.out |
| CL2 | HOLDS, **BLIND** | chain 38 `the hardened fix-packet gaps (rows 755-760)`: 8 attributed, 0 UNCITED, 0 ABSENT; 652..654 · 655..656 · 657..659. Row 760's note in RESULTS-HARDENED-IJ-1 moved no log (the mirror case named on the page did not occur) |
| CL3 | HOLDS | chain_logs `SELFTEST PASS: 5 of 5 arms` with 38 chains; census_928 2 of 2 |
| CL4 | HOLDS | uncovered_924 `--chains 38`: in a declared span 980, in none 82: 1..50, 86, 304, 995..1020, 1063..1066 |
| CL5 | HOLDS | headline_rows `--chains 38` byte-identical to row930/headline-rows.out |
| CL6 | HOLDS | census_928 `--chains 38`: `38 chains, 344 chain files; 118 citations … (105 in another span, 13 in no span)`; population 9; chain 38 reads `0 · 0`; `cited by two or more chains: 0`; controls yes, rc 0 |
| CL7 | HOLDS | `chain_logs_at.py 38 --late --chains 38`: the LATE block equals row930/late-37.out's |
| CL8 | HOLDS | the RED: run_930 unchanged with 38 chains, `run_930: rc 1`; exactly 3 of its 11 files moved, each by the page's rewrites of row930's stored bytes: shim-930-unpinned.out 4 lines (K=38, `1..38`, R2 K=39), score-930.out 2 (`CL13 FALSE (RECORDED HOLDS)`, 12 of 13), plants-930.out 2 (the CL13 plant `flips -`, 11 of 12) |
| CL9 | HOLDS | run_930 remedied (both shim calls at P = 37): 11 of 11 files byte-identical, rc 0 |
| CL10 | HOLDS | regen_931: the twelve older runs' lines equal regen-930.out's (only row927's help.out and refusals.out differ, by the same diff), run_930 same 11 of 11, `regen_931: rc 0` |
| CL11 | HOLDS | no mutant output moved. As scored, CL10 plus a name test; no plant reaches it alone (declared in plants_931) |
| CL12 | HOLDS | `shim_929.py 38`: 6 of 6; E1-E2 K=38 IDENTICAL; R2 K=39 REFUSED `1..38` |

## What changed
- tools/chain_logs.py: chain 38 appended (data only).
- object-NEXT887/row930/run_930.sh: its second shim call passes 37 (it ran with no P: a live count, row 930's own slip, found
  before this pin by a census of live `len(…)` reads). LIMIT: from here CL13 of row 930 compares two pinned runs; the stored
  file records the unpinned reading at 37 declared.
- NEW object-NEXT887/row931/: regen_931.sh (regen_930's twelve plus run_930), run_931.sh (every reader at 38; the shim ONCE),
  score_931.py, plants_931.py (copies the stored tree from score_931's own NX), the red and the stored outputs.

## Not blind (from the pin page)
The rows' words, the log headers and the files' adding commits were read before the pin; no stage file was opened and no
citation census of bf-652..659 was run. Row 760's own cell said it annotated IJ-1; the page named that as the likeliest
falsifier, and it was not one.

## Next
bf-995..1020 (26 logs, between musl v1.1.2's last, bf-994, and musl M2's first, bf-1021) and bf-1..50 as later rows. Every
stored run from here calls each reader pinned, and the census of live `len(…)` reads runs before each pin.
