# RESULTS-HEADLINE-DN-GROUND — STATUS-vir row 857, step G: musl's two x86 statements read GROUNDED by the harness

Scored 2026-12-07 by the 218th vir head against PREDICTIONS-HEADLINE-DN-GROUND as pinned (54821d09). **5 of 5 HOLD** (G1, the red
side, was measured before the pin and is recorded beside them). Instrument: vir master's harness/headline_apps.py at e1ec2dcc,
`--repo <this worktree> --sha S --list brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv` (the regenerated list). Readings:
logs/headline-apps-857-<S>.out. **ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's
region within its length.

## Verdict
- **musl v1.1.2 `__dn_expand`'s two x86 statements are GROUNDED** on the hardened x86 headline list: `dn_x86j_value` (X1, the
  value) and `dn_x86j_out` (X2, the value and dest's and base's bytes read back). Each is applied by a library `example` at one
  instance with no hypothesis left (Brownfield/S2B/X86WitDnGround.lean): S1b's D4 contents at placed addresses, `eTyDn 11 4 2`,
  CodeDn's code facts, X86WitDn's store, layout and machine, X86WitDnRun's kernel run.
- The same instrument read both rows OPEN at 572c682f, the sha before the ground file: the ground is what moved them.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| G1 | (before the pin) at 572c682f: exit 0; `dn_x86j_out` and `dn_x86j_value` OPEN; the OPEN verdict line names exactly those two | measured, the red side |
| G2 | at 54821d09: exit 0; both rows **GROUNDED**; the OPEN verdict line reads 0 | **HOLDS** |
| G3 | tools/headline_verdict_diff.py (new) over the two readings, musl's two excluded: 37 compared, 0 differ, 0 in one reading only (logs/headline-verdict-diff-857.out). Control, the same run without the exclusion: exactly the 2 musl rows differ, OPEN → GROUNDED | **HOLDS** |
| G4 | bf-991 `Brownfield.S2B.X86WitDnGround`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `declaration uses 'sorry'`; `Built … X86WitDnGround (1.2s)` | **HOLDS** |
| G5 | `git diff --diff-filter=MDR --name-only 54821d09^ 54821d09`: only brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv | **HOLDS** |
| G6 | 1 log (bf-991) and 2 readings. The price said 1–2 logs | **HOLDS** |

None of the new logs carries a home-directory path.

## musl's x86 witness, whole (PRICE-MUSL-DN-X86-WITNESS: M C B R G, 9–16 logs)
M 1 (bf-979) · C 3 (bf-980..982) · B 5 (bf-983..987, one a generator slip) · R 3 (bf-988..990) · G 1 (bf-991): **13 logs**,
inside the estimate. With X1/X2 (row 851, 5 logs), musl's x86 chain from its typed statement to a grounded headline took 18
logs since row 850; the walk (step A, 2–4) is optional and not yet taken.

## Limits
- **Each grounded statement keeps its resource-exit branch.** At this instance the x86 run reaches `done` with the related words
  OR takes a resource exit; removing that branch is the walk (step A), as for W and the c-ares whole.
- One instance; ilen15; the code facts are an instance's (CodeDn), not every parameter's.
- Row 846's limits ride with every use: `Triple` is fault freedom plus partial correctness; B1 is ASSUMED; MsgLen is a
  hypothesis of the parametric statements (closed here by `decide` at end = 11).
