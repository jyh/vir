# RESULTS-SUMCOPY-OUT — STATUS-vir row 813: sum_copy states its output at x86 (`sumcopy_x86j_out`), GROUNDED; all eight memory-writing hardened programs (row 804's family; nine `_out` statements with the whole's) now do

Written 2026-12-06 by the 194th vir head on local branch `brownfield-layer`. Pin: PREDICTIONS-SUMCOPY-OUT at 003a9076 (objects at
b7c6b606), its ADDENDUM 1 at 19b7f153 (after bf-880, before bf-881). **P1 and P3 FALSE as pinned; P1′, P2, P4 and P5 HOLD.** The row's claim (sumcopy_x86j_out green, its red as pinned, GROUNDED) stands; P3's three unbuilt modules are a known stale set (below).

## Verdicts
| id | verdict | reading |
|---|---|---|
| P1 | **FALSE** | bf-880 (ticket P1): `saltbuild EXIT=1`, ONE error in each order, at X86OutSfj.lean:36:40 (`X86.runP p`, `p : ℤ`). The `_out` generator TYPED the program binder as `p`; sum_copy's is `pr`. 17 of the 19 modules built green (X86OutSfj failed, OutGroundSfj not reached). Every listed axiom line but the failed theorem's on a subset of the three |
| P1′ | HOLDS | bf-881 (after the addendum; the tool reads the binder from the theorem's run terms): `saltbuild EXIT=0`, 0 errors in each order, 0 sorry, Built exactly X86OutSfj and OutGroundSfj. `sumcopy_x86j_out` rests on `[propext, Classical.choice, Quot.sound]` |
| P2 | HOLDS | bf-882 (the red, the OLD contents g claimed): `saltbuild EXIT=1`, exactly ONE error, at 55:55 (`hHq`) |
| P3 | **FALSE** | bf-883: `saltbuild EXIT=1` with 0 Lean errors and 0 sorry: MY footprint guard (limit 45 GB) stopped X86WitCr at 46 GB, 232 s in (`Lean exited with code 143`; logs/footprint-guard-bf-883.out). 34 of the 37 built green; X86WitCr, X86WitCrj and X86WitGenj did not |
| P4 | HOLDS | headline_apps.py (vir master e1ec2dcc) at 003a9076 on the 33-row list, run from this worktree (`--repo`), exit 0: all 33 GROUNDED, `sumcopy_x86j_out` included (logs/headline-apps-813-003a9076.out) |
| P5 | HOLDS | The pin commit modifies exactly one existing file, the list, and adds two (this row's predictions and the list's printout) |

## What stands
- **ALL EIGHT memory-writing hardened programs now state their output at x86** (row 804's family; with the c-ares whole's, nine `_out` statements are on the list) (row 804 is complete with sum_copy, the eighth). At x86, for
  every i < 16, the CPU's 8-byte word at the frame buffer's cell i after the run is
  `BitVec.ofInt 64 ((SFJ.cpyF f p pb (min n 16) (SFJ.neg16 pb g)) (pb + i))`: the first min(n, 16) cells are src's, the rest −1.
- **sum_copy's L2 post names its frame.** Plain: `SF.greenFc` leaves `cpyF f p pb (min n 16) g` (the first min(n, 16) cells copied,
  the rest as they were). Hardened: over `neg16 pb g`, because T's `--poison-join` stores −1 into all 16 cells at entry (the
  price missed it; PRICE-SUMCOPY-OUT ADDENDUM 1). `greenF` keeps its statement as greenFc's corollary, and everything that
  imported the changed files rebuilt green except three (P1's 17, P1′'s 2, P3's 34 of 37).
- **A generator defect, found by its first program whose binders differ:** tools/mk_x86_out_gen.py typed the program's name. It
  now reads it, and its five earlier outputs regenerate byte-identical.
- Logs: 4 declared probes (bf-876 to bf-879, one red) and 4 of record (bf-880 to bf-883), 8 in all, inside the price's 6–10.
- **KNOWN STALE, and a hazard for the next build that touches them:** X86WitCr (the crc32 closed witness), X86WitCrj and
  X86WitGenj are out of date in this tree's `.lake` (their sources are unchanged; nothing in them names a changed declaration;
  nothing else imports them). Rebuilding X86WitCr needs MORE than 46 GB of footprint. bf-577's "~28 GB peak" for it (12-05) predates
  the footprint guard, so it was an RSS-era reading. Its real footprint is UNMEASURED; it is a queue row of its own, never an
  incidental rebuild on this 64 GB box.
