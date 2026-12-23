# RESULTS-CHAIN-LOGS-932 — STATUS-vir row 932: chain_logs over bf-995..1020
Scored against PREDICTIONS-CHAIN-LOGS-932 (pin e6df722d, committed before chains 39-40 were declared). No Lean. Reproduce from
brownfield/: the control is object-NEXT887/row932/control/ (`shim_929.py` with no P, and at P = 40); then
`bash object-NEXT887/row932/regen_932.sh SCRATCH` (regen-932.out) and `bash object-NEXT887/row932/run_932.sh OUT`, and
`diff -r object-NEXT887/row932 OUT` shows only the four scripts, regen-932.out and control/. score_932 reads the bytes;
plants_932 shows each verdict can fail.

## Verdicts: 13 of 13 HOLD (score_932 `13 of 13 HOLD; reproduces RECORDED`; plants_932 12 of 12 flip as named)
| id | verdict | reading |
|---|---|---|
| CL1 | HOLDS | `chain_logs --chains 40`: no REFUSED, 40 sections; no WIDE, REFUSED or OWNED BY line in chains 39-40's sections; with them cut, byte-identical to row931/chain-logs-931.out |
| CL2 | HOLDS, **BLIND** | chain 39 `musl dn_total, the TripleH twin (row 862)`: 13 attributed, 0 UNCITED, 0 ABSENT; 995..996 · 997..999 · 1000..1003 · 1004..1007 |
| CL3 | HOLDS, **BLIND** | chain 40 `musl item 5 at L2, total on its domain (row 860)`: 13, 0, 0; 1008..1010 · 1011..1012 · 1013..1016 · 1017..1018 · 1019..1020. The named likeliest falsifier, 9d413703's P5d addenda in P5B and P5C, moved no log |
| CL4 | HOLDS | chain_logs `SELFTEST PASS: 5 of 5 arms` with 40 chains; census_928 2 of 2 |
| CL5 | HOLDS | uncovered_924 `--chains 40`: in a declared span 1006, in none 56: 1..50, 86, 304, 1063..1066 |
| CL6 | HOLDS | headline_rows `--chains 40` byte-identical to row931/headline-rows.out |
| CL7 | HOLDS | census_928 `--chains 40`: `40 chains, 354 chain files; 121 citations … (108 in another span, 13 in no span)`; population 9; chains 39 and 40 read `2 · 0` and `0 · 0`; `cited by two or more chains: 0`; controls yes, rc 0 |
| CL8 | HOLDS | the CONTROL: `shim_929.py` with no P at 40 chains, rc 0, 6 of 6, byte-identical to `shim_929.py 40`; each differs from row931/shim-931.out in exactly the 4 lines the page named (K=40, `1..40`, R2 K=41) |
| CL9 | HOLDS | run_931 as stored with 40 chains: `run_931: rc 0`, 10 of 10 files byte-identical (no red, as predicted: nothing in it reads a live count) |
| CL10 | HOLDS | regen_932: the thirteen older runs' lines equal regen-931.out's (only row927's help.out and refusals.out differ, by the same diff), run_931 same 10 of 10, `regen_932: rc 0` |
| CL11 | HOLDS | no mutant output moved. As scored, CL10 plus a name test; no plant reaches it alone (declared in plants_932) |
| CL12 | HOLDS | `chain_logs_at.py 40 --late --chains 40`: the LATE block equals row931/late-38.out's |
| CL13 | HOLDS | `shim_929.py 40`: 6 of 6; E1-E2 K=40 IDENTICAL; R2 K=41 REFUSED `1..40` |

## What changed
- tools/chain_logs.py: chains 39 and 40 appended (data only).
- NEW object-NEXT887/row932/: regen_932.sh (regen_931's thirteen plus run_931), run_932.sh (every reader at 40; the shim
  ONCE), score_932.py, plants_932.py (copies the stored tree from score_932's NX taken at import), control/ and the stored
  outputs. The control is stored OUTSIDE run_932 on purpose: an unpinned count in a stored run is row 930's slip, and
  control/ is read by score_932 only, never regenerated.

## Read after the score (declared): what CL7 did not predict
The 3 new citations in another span, by chain_logs' own `cites` over chains 39-40's files: RESULTS-TRIPLEH-PROBE:17 and
RESULTS-TRIPLEH-H3:34 cite bf-680 (inside the interleaved spans of c-ares A1 and sudo B1, chains 8 and 9);
RESULTS-TRIPLEH-H2:32 cites bf-952 (musl v1.1.2, chain 1). Chain 40's files cite nothing outside its span; PRICE-MUSL-ITEM5
cites no log at all under the tool's forms (`cites` on its whole text: empty), so its place in stage 1 moved no figure.

## Not blind (from the pin page)
The rows' words, the log headers, the files' adding commits and every commit touching the ten stage files (9d413703's whole
message) were read before the pin; no stage file was opened and no citation census of bf-995..1020 was run.

## Against the price
PRICE-MUSL-ITEM5 priced (b) `dn_total` at 5-11 builds and (a) part 5 at 11-21. Measured here: (b) 13 logs (2 of them the
H1 probe), over the price by 2; (a) 13 logs, inside it. A log count is a label of the chain's cost, not hours.

## Next
bf-1..50 (the 50 logs before chain 24's first, bf-51) as a later row; 86, 304 and 1063..1066 stay LATE. Every stored run from
here calls each reader pinned, and the census of chain readers runs before each pin.
