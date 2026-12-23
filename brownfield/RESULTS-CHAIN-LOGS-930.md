# RESULTS-CHAIN-LOGS-930 — STATUS-vir row 930: chain_logs over bf-457..472
Scored against PREDICTIONS-CHAIN-LOGS-930 (pin 648da96f, committed with the shim remedy before the chains were declared or
the remedy ran in a stored run). No Lean. Reproduce from brownfield/: the red is object-NEXT887/row930/red/ (run_929 with its
sources as at the pin); then `bash object-NEXT887/row930/regen_930.sh SCRATCH` (regen-930.out) and
`bash object-NEXT887/row930/run_930.sh OUT`, and `diff -r object-NEXT887/row930 OUT` shows only the sources. score_930 reads
the bytes; plants_930 shows each verdict can fail.

## Verdicts: 13 of 13 HOLD (score_930 `13 of 13 HOLD; reproduces RECORDED`; plants_930 12 of 12 flip as named)
| id | verdict | reading |
|---|---|---|
| CL1 | HOLDS | `chain_logs --chains 37`: no REFUSED, 37 sections; no WIDE, REFUSED or OWNED BY line in chains 36-37's sections; with those two sections cut, byte-identical to row929/chain-logs-929.out |
| CL2 | HOLDS, **BLIND** | chain 36 `c-ares item 5 at x86 grounded (rows 724-729)`: 13 attributed, 0 UNCITED, 0 ABSENT; 457..459 · 460..461, 463 · 462, 464..465 · 466..469, every log where the rows' words and the headers put it, the interleaved bf-462 included |
| CL3 | HOLDS, **BLIND** | chain 37 `T --poison-join (row 730)`: 3, 0, 0; one stage 470..472 |
| CL4 | HOLDS | chain_logs `SELFTEST PASS: 5 of 5 arms` with 37 chains; census_928 2 of 2 |
| CL5 | HOLDS | uncovered_924 `--chains 37`: in a declared span 972, in none 90: 1..50, 86, 304, 652..659, 995..1020, 1063..1066 |
| CL6 | HOLDS | headline_rows `--chains 37` byte-identical to row929/headline-rows.out |
| CL7 | HOLDS | census_928 `--chains 37`: `37 chains, 341 chain files; 118 citations … (105 in another span, 13 in no span)`; population 9; chains 36 and 37 read `1 · 0` each; `cited by two or more chains: 0`; controls yes, rc 0 |
| CL8 | HOLDS | `chain_logs_at.py 37 --late --chains 37`: the LATE block equals row929/late-35.out's |
| CL9 | HOLDS | the RED: run_929 unchanged with 37 chains, rc 0; 9 of its 10 files byte-identical; shim-929.out equals the stored file under the page's four rewrites (E1, E2 K=37; R1 `1..37`; R2 K=38): 4 lines moved; score-929 still `14 of 15 HOLD; reproduces RECORDED` (its CL14 reads only the last line, so no verdict of row 929 could see the move; the byte comparison did) |
| CL10 | HOLDS | run_929 pinned (`shim_929.py 35`): 10 of 10 files byte-identical, rc 0 |
| CL11 | HOLDS | regen_930: the eleven older runs' lines equal regen-929.out's (only row927's help.out and refusals.out differ, by the same diff), run_929 same 10 of 10, `regen_930: rc 0` |
| CL12 | HOLDS | no mutant output moved in any stored run. As scored it is CL11 plus a name test: no plant reaches it alone, declared in plants_930 |
| CL13 | HOLDS | `shim_929.py 37` and `shim_929.py` (unpinned, 37 declared) byte-identical, 6 of 6; E1-E2 K=37 IDENTICAL; R2 K=38 REFUSED `1..37` |

## What changed
- tools/chain_logs.py: chains 36-37 appended to CHAINS (data only; usage, refusals, --help and selftest unchanged).
- object-NEXT887/row929/shim_929.py takes an optional leading P (each child as if only the first P chains were declared;
  LIMITS in its docstring: pinned, E1-E2 hold by construction; L2 needs P ≥ 20). run_929.sh passes 35.
- NEW object-NEXT887/row930/: regen_930.sh (regen_929's eleven runs plus run_929), run_930.sh (every reader at 37, the shim
  by P = 37), score_930.py, plants_930.py, the red and the stored outputs.

## Findings
- **Row 930's own cell said run_929 was already pinned at 35; it was not.** shim_929 printed `len(CHAINS)`, read live. Found
  by reading the shim before the pin, predicted as the red (CL9) to the line, remedied by P. The stored runs whose scripts
  print a count of the declared population are pinned only when the count is.
- **plants_929 copies its stored trees from the PREVIOUS plant's tree** (`os.path.join(S.NX, d)` after `S.NX = t`), so a
  plant on a stored file reaches every later plant. Read in its code, not run: its only stored-file plant (CL1, OWNED BY →
  OWNED_BY in row926/chain-logs-926.out) edits a file only CL1 reads, and CL1 was FALSE at base, so row 929's 14 of 14 stands.
  plants_930's first run hit the same shape (0 of 12, every plant also flipping CL1 and CL9); it now copies from score_930's
  own NX (NX0), and its CL1 plant edits OUT, since a plant on row929/chain-logs-929.out reaches CL9 too.

## Not blind (from the pin page)
The rows' words, the log headers and the stage files' adding commits were read before the pin; no stage file of chain 36 or
37 was opened and no citation census of bf-457..472 was run, so CL2-CL3 are blind predictions (row 929's were read).

## Slips
- plants_930's first run (above). One empty-heredoc call to an interpreter, refused by the guard before it ran (nothing ran).

## Next
bf-652..659 (8 logs, between the hardened `_of_gen` twins' bf-651 and c-ares A1's bf-660), then 995..1020 and 1..50 as later rows; every
stored run from here pins its reader AND every printed count of the declared chains.
