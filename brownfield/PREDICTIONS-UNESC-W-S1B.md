# PREDICTIONS-UNESC-W-S1B — STATUS-vir row 823 S1b: the SPEC of sudo 1.9.5p2's set_cmnd W twin, checked against the native binary (pinned before its build)

Written 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, after S1's skeleton half (RESULTS-UNESC-W-S1, 7/7).
**Pinned BEFORE any build of these objects.** S1b is S1's second half (PRICE-UNESC-W-0B §2: the spec, the precondition on the
tags, the post). **Every result names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS
(0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## The objects
- `Brownfield/UnescWSpec.lean` (2,298 B, hand-written, namespace Brownfield.WV), on D6's `unesc` and `bsR`:
  `argW` (argument t's bytes up to its string's least zero), `joinW` (each argument's unescape and one space, in NewArgv's order:
  D6's `joinS` with one argument per TAG), `sizeW` (Σ (strlen + 1), the size the sizing loop asks: heapcap's call), `TagsW`
  (NewArgv's cells 1..m are the tags, each 1 or 2, cell m + 1 is zero). The fixed release's claimed result (S4): `(true, 0)`,
  call holding `(joinW …).dropLast ++ [0]` over gC.
- `tools/mk_unesc_w_spec_check.py` (new) → `Brownfield/UnescWSpecCheck.lean` (generated, 18 examples) and
  `attempts/UnescWSpecCheckRed.lean` (generated): from `object-SUDO/w.native.txt` (row 818's native table), every p2 row inside
  the contract (result STR; AV terminated; tags in 1..2; every named string NUL-terminated): rows 1, 2, 3, 5, 6, 7, 8, 9, 10.
  EXCLUDED, each with its reason in the file's header: row 4 (NULL: no argument), rows 11 and 12 (ASAN: a string or AV with no
  terminator), row 13 (T-ONLY: tag 3). Per row: the spec's heap `(joinW …).dropLast ++ [0]` EQUALS the native STR bytes, and
  `|joinW …| ≤ sizeW …` (S fits the heap the sizing loop asks), each by `decide +kernel`. The red: row 1's heap example with the
  native STR's first byte plus one (98 for 97). No expected byte is typed: each comes from the native table.
- `open_census.py` over the three Lean files: 0 findings.

## Predictions
| id | prediction |
|---|---|
| US1B-1 | The two generated files equal a fresh regeneration (`cmp` 0 each), at the pin and at scoring. |
| US1B-2 | bf-889, `PRIO=P1 ./logged-build.sh bf-889 Brownfield.UnescWSpecCheck` (it builds UnescWSpec too): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. **The spec agrees with the native binary on all 9 rows inside the contract, and S fits the heap asked on each.** |
| US1B-3 | bf-890, `PRIO=P1 ./logged-build.sh bf-890 attempts/UnescWSpecCheckRed.lean`: `saltbuild EXIT=1`; exactly 1 error in both orders, at 11:187, `Tactic \`decide\` proved that the proposition … is false`; no abort. |
| US1B-4 | 2 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files at scoring. |

## What would show it wrong
- A heap example FALSE: the spec (D6's `unesc` per tag) and the native W twin disagree on that row: a finding about the spec or
  about D6's unescape model, recorded with the row, never repaired by changing the expected bytes.
- A fit example FALSE: the fixed release can write past the size asked on a row inside the contract (it would contradict the
  differential's clean native run on that row).
