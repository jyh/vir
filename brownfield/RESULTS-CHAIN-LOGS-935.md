# RESULTS-CHAIN-LOGS-935 — STATUS-vir row 935: chain_logs over bf-1..50
Scored against PREDICTIONS-CHAIN-LOGS-935 (pin e2c04c4b, committed before chains 41-42 were declared). No Lean. Reproduce from
brownfield/: the control is object-NEXT887/row935/control/ (`shim_929.py` with no P, and at P = 42); then
`bash object-NEXT887/row935/regen_935.sh SCRATCH` (regen-935.out) and `bash object-NEXT887/row935/run_935.sh OUT`, and
`diff -r object-NEXT887/row935 OUT` shows only the four scripts, regen-935.out and control/. score_935 reads the bytes;
plants_935 shows each verdict can move.

## Verdicts: 11 of 13 HOLD, 2 FALSE as worded (score_935 `11 of 13 HOLD; reproduces RECORDED`; plants_935 12 of 12 flip as named)
| id | verdict | reading |
|---|---|---|
| CL1 | HOLDS | `chain_logs --chains 42`: no REFUSED, 42 sections; no WIDE, REFUSED or OWNED BY line in chains 41-42's sections; with them cut, byte-identical to row932/chain-logs-932.out |
| CL2 | HOLDS, **BLIND** | chain 41 `the first-step spike (rows 468-479)`: 25 attributed, 0 UNCITED, 0 ABSENT; one stage, 1..25. The named likeliest falsifier missed: RESULTS-SPIKE cites bf-001 |
| CL3 | HOLDS, **BLIND** | chain 42 `T's layer and BF5 over it (rows 510-515)`: 25, 0, 0; 26..29 · 30..46 · 47..48 · 49..50. G1's two unnamed builds (bf-030, 031) are cited, and TL-GREEN's Addendum 2 cites neither R2 log |
| CL4 | HOLDS | chain_logs `SELFTEST PASS: 5 of 5 arms` with 42 chains; census_928 2 of 2 |
| CL5 | HOLDS | uncovered_924 `--chains 42`: in a declared span 1056, in none 6: 86, 304, 1063..1066 |
| CL6 | HOLDS | headline_rows `--chains 42` byte-identical to row932/headline-rows.out |
| CL7 | **FALSE as worded** | census_928 `--chains 42`: `42 chains, 360 chain files; 122 citations … (114 in another span, 8 in no span)`, not 10; population **7**, `0, 86, 304, 1063..1066` (with a log 6, without 1); chain 42 reads `0 · 1  0`, not 0 in no span. The rest HOLDS: 42 chains and 360 files, chain 27 `4 · 0`, chain 41 `0 · 0`, `cited by two or more chains: 0`, controls yes, rc 0 |
| CL8 | HOLDS | the CONTROL: `shim_929.py` with no P at 42 chains, rc 0, 6 of 6, byte-identical to `shim_929.py 42`; each differs from row932/shim-932.out in exactly the 4 lines the page named |
| CL9 | HOLDS | run_932 as stored with 42 chains: `run_932: rc 0`, 10 of 10 files byte-identical |
| CL10 | HOLDS | regen_935: the fourteen older runs' lines equal regen-932.out's (only row927's help.out and refusals.out differ, by the same diff), run_932 same 10 of 10, `regen_935: rc 0` |
| CL11 | HOLDS | no mutant output moved. As scored, CL10 plus a name test; no plant reaches it alone (declared in plants_935) |
| CL12 | **FALSE as worded** | `chain_logs_at.py 42 --late --chains 42`: `LIMIT the block stepper: 5, 7, 26` is gone, as predicted, but a new line `LIMIT T's layer and BF5 over it: 0` stands, and the count line reads `1 numbers a LIMIT in 1 chains`, not `0 … in 0` |
| CL13 | HOLDS | `shim_929.py 42`: 6 of 6; E1-E2 K=42 IDENTICAL; R2 K=43 REFUSED `1..42` |

## Why CL7 and CL12 are false: a placeholder read as a log, and a count of the page's own
- **One cause for both:** PREDICTIONS-T-LAYER:66 names its instrument as `logs/bf-0NN.log`, a placeholder for "the bf logs",
  and the tool's rule reads `bf-0` there as a citation of bf-0, a number with no log. The page joined chain 42's first stage
  by this pin's declared choice (it records the base build bf-026). It cites 0, 26, 27, 28 under the tool's forms, and
  RESULTS-T-LAYER cites 26..29, so it owns no log the stage would not own without it: the choice moved no attribution and
  added only the 0. The census printed it in its third state (`NO LOG`); the LATE block took it as a LIMIT.
- **CL7's 10 was wrong before the 0:** the page computed 13 − 3, taking chain 27's three early numbers as three citations.
  The census counts a citation per line: row932's census lists 5, 7 and 26 at RESULTS-STEPPER.md:75 and :119, so six left
  "no span" (13 − 6 = 7, and the 0 makes 8). The paired move is in the other count: 108 → 114 in another span.
- The plants show each FALSE is exactly these texts: CL7's plant writes the page's three figures into the census output
  and CL7 reads HOLDS; CL12's removes the 0's LIMIT line and restores the count, and CL12 reads HOLDS.

## What changed
- tools/chain_logs.py: chains 41 and 42 appended (data only).
- NEW object-NEXT887/row935/: regen_935.sh (regen_932's fourteen plus run_932), run_935.sh (every reader at 42; the shim
  ONCE), score_935.py (score_932's helpers copied verbatim), plants_935.py (copies the stored tree from score_935's NX taken
  at import), control/ and the stored outputs. The control is stored OUTSIDE run_935, as row 932's was.

## Read after the score (declared)
- Chains 41-42 cite nothing in another span (census rows `0 ·`). Every number RESULTS-SPIKE cites is in 1..25; the four
  RESULTS files of chain 42 cite only their own stage's logs (4 · 17 · 2 · 2 numbers); the one citation outside a span is the 0.
- Two runs of run_935 (before and after RECORDED took the measured verdicts) wrote byte-identical outputs.

## Next (declared, not done here)
The placeholder is a reading the tool has no form for: `bf-0NN` cites 0 (other placeholder shapes not tried). Either chain
42's first stage drops PREDICTIONS-T-LAYER (it owns no log), or chain_logs learns the placeholder as NOT READ, red first on a
fixture, with a census of the form over every chain file. Either is a later row, predicted first: this declaration stands
as pinned. bf-86, 304 and 1063..1066 stay LATE; every log before chain 24's first (bf-51) is now in a declared span.

## Against the price
No price page exists for either chain (declared at the pin). A log count is a label of the chain's cost, not hours.
