# RESULTS-HEADLINE-DN-M2-GROUND — STATUS-vir row 876, step G: M2's two x86 statements read GROUNDED by the harness

Scored 2026-12-07 by the 236th vir head against PREDICTIONS-HEADLINE-DN-M2-GROUND as pinned (f806ae25). **5 of 5 HOLD** (G1, the
red side, was measured before the pin and is recorded beside them). Instrument: vir master's harness/headline_apps.py at e1ec2dcc,
`--repo <this worktree> --sha S --list brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv` (the regenerated list). Readings:
logs/headline-apps-876-<S>.out. **ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's
region within its length.

## Verdict
- **The agent-written musl fix M2's two x86 statements are GROUNDED** on the hardened x86 headline list: `dnM2_x86j_value` (X1,
  the value) and `dnM2_x86j_out` (X2, the value and dest's and base's bytes read back). Each is applied by a library `example`
  at one instance with no hypothesis left (Brownfield/S2B/X86WitDnM2Ground.lean): S1b's D4 contents at placed addresses,
  `eTyDnM2 11 4 2`, CodeDnM2's code facts, X86WitDnM2's store, layout, machine and spec result at walkM2_ends' fuel,
  X86WitDnM2Run's kernel run.
- The same instrument read both rows OPEN at 321beb4d, the sha before the ground file: the ground is what moved them.
- **All three agent-written fixes now reach a grounded x86 headline:** c-ares's A1 and sudo's B1 (rows 765–771) and musl's M2
  (rows 873–876). M2's has no x86 VERSION theorem (PRICE-MUSL-M2-X86: "Not priced here").

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| G1 | (before the pin) at 321beb4d: exit 0; `dnM2_x86j_out` and `dnM2_x86j_value` OPEN; the OPEN verdict line names exactly those two | measured, the red side |
| G2 | at f806ae25: exit 0; both rows **GROUNDED**; the OPEN verdict line reads 0 | **HOLDS** |
| G3 | tools/headline_verdict_diff.py over the two readings, M2's two excluded: 39 compared, 0 differ, 0 in one reading only (logs/headline-verdict-diff-876.out). Control, the same run without the exclusion: exactly the 2 M2 rows differ, OPEN → GROUNDED | **HOLDS** |
| G4 | bf-1051 `Brownfield.S2B.X86WitDnM2Ground`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `declaration uses 'sorry'`; `Built … X86WitDnM2Ground (1.1s)` | **HOLDS** |
| G5 | `git diff --diff-filter=MDR --name-only f806ae25^ f806ae25`: only brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv | **HOLDS** |
| G6 | 1 log (bf-1051) and 2 readings | **HOLDS** |

None of the new logs or readings carries a home-directory path (`grep -c -F` over each: 0; control: logs/bf-356.log reads 1).

## M2's x86 witness, whole (PRICE-MUSL-M2-X86: M C B R G, 4–9 logs)
C 3 (bf-1040..1042) · B 4 (bf-1043..1046) · M 1 (bf-1047) · R 3 (bf-1048..1050) · G 1 (bf-1051): **12 logs**, past the price's
upper bound 9 (v1.1.2's witness: 13). With S12, stage 3 and X1/X2 (rows 873–875), M2's x86 chain from its typed statement to a
grounded headline took **24 logs, bf-1028..bf-1051** (S12 2, stage 3 6, X1/X2 4, the witness 12), inside the page's total
12–29 (v1.1.2's 32, the walk included); the walk (row 877) is next.

## Limits
- **Each grounded statement keeps its resource-exit branch.** At this instance the x86 run reaches `done` with the related words
  OR takes a resource exit; removing that branch is the walk (row 877), as for v1.1.2, W and the c-ares whole.
- One instance; ilen15; the code facts are an instance's (CodeDnM2), not every parameter's.
- Row 846's limits ride with every use: `Triple` is fault freedom plus partial correctness; B1 is ASSUMED; MsgLen is a
  hypothesis of the parametric statements (closed here by `decide` at end = 11).
