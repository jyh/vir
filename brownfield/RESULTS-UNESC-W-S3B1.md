# RESULTS-UNESC-W-S3B1 — STATUS-vir row 823 S3b-1: the W twin's OUTER copy loop (scored against PREDICTIONS-UNESC-W-S3B1)

Scored 2026-12-06 by the 197th vir head on local branch `brownfield-layer`; the pin is 5d5c9103 (predictions and both Lean files,
before any build). **Every result names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds
TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## Scores: 3 of 3 HOLD
| id | verdict | the reading |
|---|---|---|
| US3B1-1 | **HOLDS** | bf-896 (`Brownfield.GreenUnescWJV2b`): `saltbuild EXIT=0`, 0 errors in both orders (A 0, B 0), 0 `sorry`; `w23V` and `w11V` each `[propext, Classical.choice, Quot.sound]` (log lines for GreenUnescWJV2b.lean:124 and :125). The module built in 5.3 s. |
| US3B1-2 | **HOLDS** | bf-897 (`Brownfield.GreenUnescWJV2bRed`): `saltbuild EXIT=1`, exactly 2 errors (A 0, B 2), at 36:20 (`w23V_av`'s `exact jWv H rfl rfl`) and 44:59 (`w11_end_tag1`'s `exact jWv (w27V …)`), each `Application type mismatch`. No other site. |
| US3B1-3 | **HOLDS** | 2 logs (bf-896, bf-897). `git diff --name-only --diff-filter=MDR 5d5c9103^..HEAD` listed 0 files before this commit, which adds only. |

## What is now proved (Lean, over T's unmodified hardened W term)
- **w23V**: from block 23 with |P| = t ≤ D and P ++ (32 :: rest) = S, the run meets the value post, given the continuation at
  block 11 with av + 1 and P ++ [32] (when t < D). The room check's NULL arm closes by S3a's `nullW`; the other arm steps blocks
  25 (the space, to's probe) and 26 (`av++`, av's probe on NewArgv at 0 ≤ av < La); from is not stepped.
- **w11V**: the OUTER loop at block 11 for any tag list ts that NewArgv holds from av (`TagsAt`: each 1 or 2, then a zero) with
  av + |ts| < La: P ++ joinW … ts = S, |P| = t ≤ D (t ≥ 1 if ts = []) gives the value post `vOfP S D` / `hOfP call fu S D`.
  Tag 1 runs S2's `w13V1` (s1, z1), tag 2 `w13V2` (s2, z2), each from offset 0; the zero ends through `w27V`.
- Block 11's test was decided by the cell's value in context (`fa (NewArgv + av) = j`, the load's form), at the first build; the
  tag case's `rw` and the end case's unification both met the stepped state's tag term.
- **The red file proves the steps are load-bearing:** dropping block 26's `av++` from the claim, and claiming the end at a cell
  that holds a tag, each fail at the jump.

## Not covered here (S3b-2 and S4)
The entry (W's blocks 0–10: the sizing walk, `for.end`, the malloc's `ite false`, `if.end`), the bridge from `TagsW` (S1b's
spec) to `TagsAt` at av = 1, and the claim against `joinW`/`sizeW`.

## Disclosed
- bf-897 was fired in the background and ENDED before its registry call ran (the call found no pid); it has no registry row.
  A seat card says to run an idle-queue build in the foreground; bf-896 was registered and retired.
- bf-897's log carried one home path in its LEAN_PATH trace; rewritten to the committed form (`~/fleet`, `~`) before the add.
- `open_census.py` read 0 findings over both files (its own note: 1 same-named declaration outside the import closure, not in
  scope).
