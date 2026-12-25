# RESULTS — row 708 step 3: c-ares CVE-2016-5180, the COUNT against the WRITER (PREDICTIONS-CARES-NATIVE, pinned at 71f59ab)

Scored 2026-12-04 by the 164th vir head on local branch `brownfield-layer`. Two runs of tools/cares_native.py at 71f59ab, each into
its own scratch directory: the census (verdict `ALL HOLD`, rc 0) and `--mutant-fix` (verdict `ALL HOLD`, rc 0, both reds FIRE).
No Lean in this step. **Score: 5 of 5 HOLD.**

## Verdicts
| id | verdict | the reading |
|---|---|---|
| CN1 | **HOLDS** | `population: 5471 names`, `names with endsEsc: 191`; the model `EQ/off 5280, FIX/bug 191`; the FIX cases one byte past p1's room: `191 of 191`. |
| CN2 | **HOLDS** | Native: both builds rc 0, 0 warning lines; p1 `5471 case block(s) of 5471, 191 ASan report(s)`, p2 `… 0 ASan report(s)`; classes `EQ/off 5280, FIX/bug 191`; `disagrees with the model on 0 of 5471` (exact: the size, and a fault's kind, region and offset, so each of the 191 is a WRITE at offset = p1's size). |
| CN3 | **HOLDS** | T: `EQ/off 5280, FIX/bug 191`, `0 of 5471` disagreements, sizes included; `outcomes agreeing as the movechk probe … 191`. |
| CN4 | **HOLDS** | Off the bug, all 5,280 names are EQ on all three axes: p1 and p2 return the same value and write the same bytes. DIFF, BOTH and BREAK are 0 on every axis. |
| CN5 | **HOLDS** | `--mutant-fix` (p2 at n + 1; its IR rc 0): the model, native and T each `BREAK/off 570, EQ/off 4710, FIX/bug 191`; native p2 `570 ASan report(s)`; each axis `0 of 5471` against the mutant model; `RED NATIVE: FIRES`, `RED T: FIRES`; T's probe-shaped outcomes `761`. |

## What it says about the bug and the fix (narrowed form, D1–D6)
- **The bug class is exact on this population:** p1 (c-ares 1.11.0's count) under-sizes the name part by ONE byte on exactly the
  names whose last label ends in an escaped dot (`endsEsc`, defined from the name by the writer's own scan; *row 1122:* so it asks also that the writer ACCEPTS the name: a refused name that ends so, as `.\.`, is off the bug, `RESULTS-CARES-OWN.md`, "Which names"; *row 1130:* and the NAME has to end on that dot: with a closing dot behind it, as `a\..`, a name is off the bug. The words before this parenthesis take 49 such names of the test's 5,471, and the count is short on none of them (`tools/cares_last_label_check.py`)), and on no other
  name. That is the advisory's "single-byte buffer overwrite … when the name ends with an escaped dot", measured.
- **Item 5 for c-ares holds with no domain clause beyond the bug:** off the bug the fix changes nothing a caller sees. This differs
  from sudo CVE-2021-3156, where the fix also changed 1,801 values that p1 returned without faulting (RESULTS-SUDO-ITEM5). The
  reason is structural: c-ares's fix changes only the SIZE; the writer is the same function in both versions.
- **The two axes see the overwrite at the same offset in different instructions:** native at the writer's final `*q++ = 0`
  store; T (movechk) at the `q++` before it, whose new offset leaves [0, R] (step 2's probe shape, here pinned in advance).

## Addendum 1 (same head, after the commit 49f42aa): ERRATUM E1 (object-CARES/ERRATA-CARES.md)
The writer's `len` is `int` in 1.11.0 and `size_t` in 1.12.0. The object's writer is 1.11.0's. On this population (every name
under 70 bytes) the two writers agree at every step, so **no verdict above moves**. Two sentences of this file are FALSE as
written beyond it: "c-ares's fix changes only the SIZE; the writer is the same function" (the fix also changes the counter's
type), and "the writer is shared" below. Item 5 at L2 therefore carries a domain clause after all: labels under 2^31 − 1 bytes.

## For row 709 (L2)
- p2's writer is safe under its sizing hypothesis: 0 faults in 5,471 names on every axis, here and in step 2's XM6 (10,942
  cases, at len + 2 and len + 1).
- p1 is refuted at a census witness: any of the 191. The smallest, read by a script over the tool's own functions (not typed):
  the 2-byte name `\.`, the only bug name of length 2; p1's count is 2, the writer returns 3 in a large room, and in p1's room
  of 2 it faults writing offset 2. Row 709's pin names its witness from this population by script.
- The value claim needs no domain: by CN4, off the bug the two versions' values are equal because the writer is shared.
