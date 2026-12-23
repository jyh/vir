# RESULTS-CHAIN-LOGS-929 — STATUS-vir row 929: chain_logs over bf-346..399
Scored against PREDICTIONS-CHAIN-LOGS-929 (pin 000f770d, committed before the chains or either remedy ran in a stored run).
No Lean. Reproduce from brownfield/: the red is object-NEXT887/row929/red/ (run_928 with its sources as at the pin); then
`bash object-NEXT887/row929/regen_929.sh SCRATCH` (regen-929.out) and `bash object-NEXT887/row929/run_929.sh OUT`, and
`diff -r object-NEXT887/row929 OUT` shows only the sources. score_929 reads the bytes; plants_929 shows each verdict can fail.

## Verdicts: 14 of 15 HOLD (score_929 `14 of 15 HOLD; reproduces RECORDED`; plants_929 14 of 14 flip as named)
| id | verdict | reading |
|---|---|---|
| CL1 | **FALSE as worded** | "no OWNED BY line anywhere" is false: 141 OWNED BY lines sit in the sections of chains 3, 8, 9, 16 and 19 (20 · 11 · 13 · 80 · 17), there before this row (rows 918-921). The rest HOLDS: no REFUSED, 35 sections, no WIDE, REFUSED or OWNED BY line in chains 32-35, and the output with those four sections cut is byte-identical to row926/chain-logs-926.out. The clause was typed from a remembered population (row 926's CL1 carried the same word). |
| CL2 | HOLDS | chain 32 `stage-3 step profiles (rows 611-613)`: 2 attributed, 0 UNCITED, 0 ABSENT; 1 · 0 · 1 |
| CL3 | HOLDS | chain 33 `#stmt_rename (row 591)`: 2, 0, 0; 348..349 |
| CL4 | HOLDS | chain 34 `sudo item 5 at L2, D6 (row 704)`: 3, 0, 0; 350..352 |
| CL5 | HOLDS | chain 35 `c-ares at L2 (row 709)`: 47, 0, 0; 9 · 4 · 4 · 7 · 6 · 6 · 3 · 3 · 3 · 2, every row 709 figure |
| CL6 | HOLDS | chain_logs `SELFTEST PASS: 5 of 5 arms` with 35 chains (L3, L4 read every declared chain file); census_928 2 of 2 |
| CL7 | HOLDS | uncovered_924 `--chains 35`: in a declared span 956, in none 106: 1..50, 86, 304, 457..472, 652..659, 995..1020, 1063..1066 |
| CL8 | HOLDS | headline_rows `--chains 35` byte-identical to row926/headline-rows.out |
| CL9 | HOLDS | census_928 `--chains 35`: population 9 (5, 7, 26, 86, 304, 1063..1066); chains 32-35 add no number in no span; `cited by two or more chains: 0`; controls yes, rc 0 |
| CL10 | HOLDS | `chain_logs_at.py 35 --late --chains 35`: the three TAKEN lines (6 logs); one LIMIT, the block stepper 5, 7, 26; UNDECLARED none; `6 logs taken in 3 chains; 3 numbers a LIMIT in 1 chains` |
| CL11 | HOLDS | the RED: run_928 unpinned with 35 chains, rc 1; score_928 `9 of 20 HOLD; DIFFERS from RECORDED` in exactly CS5 (FALSE→HOLDS), CS6, LT1-LT4 and LT9 (HOLDS→FALSE); census-928, late-26, late-31, late-tiers-31 (and so score-928, plants-928) moved; mutants-928 did not |
| CL11' | HOLDS | run_928 pinned (census `--chains 31`; the three `--late` reports through `chain_logs_at.py 31`): 10 of 10 files byte-identical, rc 0 |
| CL12 | HOLDS | regen_929: the ten older runs' lines equal regen-928.out's (only row927's help.out and refusals.out differ, by the same diff), run_928 same 10 of 10, `regen_929: rc 0` |
| CL13 | HOLDS | no mutant output moved in any stored run. ⚠️ As scored it is CL12 plus a name test: no plant reaches it alone (a DIFFERS line moves CL12's ten lines), declared in plants_929 |
| CL14 | HOLDS | shim_929 6 of 6: at K = 35 the shim is byte-identical to chain_logs for `--chains 35` and `--late --chains 35`; K = 19 `--late` rc 0; its mutant without the LATE filter REFUSED rc 5 (`LATE names 'adler plain S2B (row 588)', which is no declared chain`); K = 0 and 36 REFUSED rc 5 |

## What changed
- tools/chain_logs.py: chains 32-35 appended to CHAINS (data only; usage, refusals, --help and selftest unchanged, so no stored
  refusal, help or mutant anchor moved).
- NEW tools/chain_logs_at.py K ARGS: chain_logs with only its first K chains declared (LATE filtered to them). Its LIMITS: a
  LATE entry added later for one of the first K chains moves a run pinned here; stage files are read as they stand.
- object-NEXT887/row928/census_928.py takes a leading `--chains K`; run_928.sh pins its census and three `--late` reports at 31.

## Not blind (from the pin page)
CL2-CL5's in-span attribution was read from a citation census before the pin; the blind predictions were CL6-CL14 and the
out-of-span half of CL9/CL10.

## Slips
- CL1's "anywhere" (above). plants_929's first CL8 plant demanded its needle occur once (it occurs per theorem): a plant
  defect, re-keyed to `adler_x86 ` (1 occurrence) before the stored run; the first run's other 13 plants flipped as named.

## Next
bf-457..472, 652..659, 995..1020 and 1..50 as later rows; any `--late` run stored from here is pinned by chain_logs_at.py.
