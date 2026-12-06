# PREDICTIONS-CARES-WHOLE-S4C-2 — STATUS-vir row 792 S4c-2: the OPT branch, the final theorem, two witnesses (pinned before its build)

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why
S4c-1 proved `queryW0`, the whole against `CWS.query` with max_udp_size = 0 (green at bf-762). S4c-2 closes the rest of row 792:
- the max_udp_size ≠ 0 branch;
- one theorem for every max_udp_size;
- the witness S4c-1 owed. A seat card asks for one closed instance whose hypotheses are
  discharged concretely, so the theorem is not vacuous.

## The objects (HAND-WRITTEN; no generator change)
- **`Brownfield/GreenCaresWholeJS4c2.lean`** holds:
  - **`queryW1`** (max_udp_size ≠ 0, `Lc = z + 29`). It runs queryW0's chain with three changes:
    - w4n replaces w4;
    - endW's H52 is absurd, and its H47 is live;
    - between endW and w52nX come **opt47W** (memset 11 appends 11 zeros) and **optW** (the OPT record into them). The buffer
      at 52 is shown to be `qbytes` with its OPT tail `[0] ++ be16 41 ++ be16 udp ++ [0, 0, 0, 0, 0, 0]`, and the bound is
      282.
  - Every argument count was checked by script against the binder lists: 17 refines, 0 off.
  - **`queryW`**: for every max_udp_size, `Lc = z + 18 + (if max_udp_size = 0#32 then 0 else 11)`, by cases into queryW0 or
    queryW1.
  - **Two witnesses**, each `example … := queryW …` on the name "a" (its NUL at 1, `fn a = 97` at 0 and 0 elsewhere,
    Ln = 2). The first takes max_udp_size = 0#32 with a 19-byte region; the second takes 1280#32 with 30 bytes. Every
    hypothesis is discharged concretely (`decide`, `omega`, `simp`).
- **`Brownfield/GreenCaresWholeJS4c2Red.lean`** was spliced by script from the green text: queryW1 whole, with one statement
  change. `queryW1_tag` claims *bufp holds query's tag + 1.
- The open-collision census reads 0 findings on both files.

## Predictions
| id | prediction |
|---|---|
| WS4C2-1 | bf-764, `PRIO=P2 ./logged-build.sh bf-764 Brownfield.GreenCaresWholeJS4c2`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. `queryW1` and `queryW` print axioms within the standard three, and both witnesses elaborate. |
| WS4C2-2 | bf-765, `PRIO=P2 ./logged-build.sh bf-765 Brownfield.GreenCaresWholeJS4c2Red`, ends with `saltbuild EXIT≠0` and exactly 3 errors, one at each terminal's *bufp bullet: :64 (Hfail), :104 (53) and :116 (54/55). There is no timeout and no error on any other line. If WS4C2-1 fails, the red file is regenerated from the fixed text and re-pinned by ADDENDUM before its build. |
| WS4C2-3 | 2–4 object logs. queryW1 follows queryW0's green text. What is new is unmeasured: the opt47W and optW links, the OPT tail's list equation, the 282 arithmetic, and the witnesses' concrete discharges. |
| WS4C2-4 | No file that existed before the pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists, at most, the two S4c-2 files themselves. |

## ADDENDUM 1 (after bf-765's green, BEFORE any build of the red file)
- **WS4C2-1 failed as pinned.** bf-764 ended with `saltbuild EXIT=1` and exactly 2 errors, both `unsolved goals`, at :150 and
  :158, in the two witnesses' `hbyte` (case neg).
  - simp took `0 + j` to `j` in the goal but not in the case hypothesis `¬0 + j = 0`. This is the simp-zero form again.
  - The fix splits on `j = 0`.
  - `queryW1` and `queryW` already checked at bf-764 and printed the standard three axioms.
- bf-765 is green: `saltbuild EXIT=0`, 0 errors, 0 `sorry`, 0 timeout lines; both theorems print the standard three, and both
  witnesses elaborate.
- The fix touches only the witnesses. The red file splices queryW1 alone, and a fresh splice from the fixed text is `cmp` 0 to
  it.
- **WS4C2-2′ (replaces WS4C2-2):** bf-766, `PRIO=P2 ./logged-build.sh bf-766 Brownfield.GreenCaresWholeJS4c2Red`, ends with
  `saltbuild EXIT≠0` and exactly 3 errors, at :64, :104 and :116. There is no timeout and no error on any other line.
