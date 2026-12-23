# RESULTS — STATUS-vir row 745, p1's stages 1 + 2 and 3: the HARDENED vulnerable loop typed and in range (pinned 43014c2)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: bf-592 (the pre-pin measurement) and the pin with its
derivation tool (43014c2); the objects, committed before any build (ed6004a); bf-593 (RED, a renamer miss); ADDENDUM 1 and the
repair (d7dd0da); bf-594 (green); ADDENDUM 2 and both reds (0492aee); bf-595, bf-596 (the reds).

**p1's typed instance carries the value with ONE premise more than the plain one (`S2BS.upj_value_typed` = `up_value_typed` +
`hbyte`), and the hardened p1 term evaluates in range from the plain claim's one hypothesis.** Stage 3's two-arm block (block 9)
was MEASURED before the pin (203,091 heartbeats) and carried its disclosed budget from the first draft, so the miss D6's stage 3
paid for did not recur. The one red build was mine: a dotted token (`Γp.length`) that the exact-token rename and its stale check
both missed.

| id | measured | verdict |
|---|---|---|
| HP7 | The six files byte-equal to the budgeted dry run at ed6004a (`cmp` each). The dry run carried ADDENDUM 1's defect; the repaired StaticsUpj differs from ed6004a's at line 50 only. | **HOLDS** |
| HP8 | bf-593, the first build: `saltbuild EXIT=1`, ONE error (StaticsUpj :50:94, `Unknown identifier Γp.length`), a renamer miss. After the repair, bf-594: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the controls as for the plain loop; `upj_value_typed` = the plain hypotheses + `hbyte` (the tool's map-back); both in-range claims the plain ones renamed; every axiom set within the three; only `y9R` carries a budget. | **FALSE as worded** (not green at the first build; green after a one-line repair) |
| HP9 | bf-595 (audit, red A): `saltbuild EXIT=1`, **ONE error, at :49:105**, as ADDENDUM 2 placed it. | **HOLDS** |
| HP10 | bf-596 (audit, red B): `saltbuild EXIT=1`, **ONE error, at :216:32**, as ADDENDUM 2 placed it. | **HOLDS** |
| HP11 | 5 logs (bf-592 measurement, bf-593 red, bf-594 green, bf-595, bf-596) against the bound 5. `git diff --name-only --diff-filter=MDR 43014c2^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**4 of 5 HOLD; HP8 false at the first build by a renamer miss of mine.**

## What it says, and what it does not
- A token-level renamer must treat a dotted token (`Γp.length`, `SRCP.x`) as carrying the name it renames; its stale check must
  search by pattern, not by the exact plain token. The fixed tool does both.
- p1's stage 4a (X86Up → X86Upj: `upj_noFaultPV` and `unesc_p1_x86j_value`) and the version theorem over D6 and p1 are not done.
  7 logs so far for p1 (bf-590..596) against its 5–10.
