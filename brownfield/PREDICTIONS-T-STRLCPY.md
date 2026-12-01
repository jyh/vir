# STATUS-vir row 535: T learns strlcpy's two constructs (C4 copy slots, C5 pointer difference) — predictions, pinned BEFORE any change

Written 2026-12-01 by the 118th vir head on local branch `brownfield-layer`, after the intake census (SURVEY-STRLCPY, fca618f).
**When this file is committed, T is at f66750d's bytes, no fixture of this row exists, and no tool of this row exists.** The writer
is also the builder. No Lean in this row: the safety triple is the next row, priced first.

## The design, fixed here
- **C4, a COPY slot.** A pointer slot may now hold, besides a region base (as today) and a gep of its own pointer (C1), a pointer
  LOADED FROM ANOTHER POINTER SLOT (`q = p`). Such a slot is MOVING: its offset is a state component, and its region is the
  source slot's one region.
  - The region is resolved in a second pre-pass after the base stores.
  - A copy whose source region is unknown, or a slot that would hold two regions, is refused.
  - Under `--movechk` a copy is NOT probed: it forms no new pointer.
- **C5, a pointer difference.** `%a = ptrtoint ptr %p to i64` binds no code; it records (region, offset). `sub i64 %a, %b` of two
  such values of ONE region whose cells are `i8` is their OFFSET difference:
  - in default mode, the int expression `o_p − o_q`;
  - in layer mode, `letOp (ofInt 64) [o_p − o_q]`.
- **C5 is refused in three cases:**
  - two regions ("pointer difference across two regions": C defines p − q only within one object);
  - a region whose cells are not i8, because clang's following `sdiv exact` by the element size would divide an element
    difference again;
  - any other use of a `ptrtoint` value (it is not a value T models).
- **Fixtures** (probes/strlcpy/, clang -O0 by the object's CMD), each over a 16-cell i8 region:
  - `c4_copy(p, n)`: move p n times, then `q = p; p = q; return *q + *p;`. C gives 2·cell[n].
  - `c5_diff(p, n)`: `q = p`, then step p while `n > 0 && *p`, and `return p − q;`. C gives the count stepped.
  - `c5_cross(p, q)`: `return p − q;` on two parameters. Refused (two regions).
  - `c5_wide(p, n)`: an `int32_t *` version of c5_diff's walk, `return p − q;`. Refused (cells not i8).

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| SL1 | **RED FIRST.** On T at f66750d, all four fixtures are REJECTED in every mode. c4_copy, c5_diff and c5_wide fail at C4's message (`… which is not a region base`); c5_cross fails at the `ptrtoint` line (`outside the first subset`). | `tools/check_t_strlcpy.py <T>` (new; C's values computed by the tool from the inputs) | any fixture accepted, or another message | blind |
| SL2 | On the new T: c4_copy and c5_diff are ACCEPTED in all 8 modes and give C's values on fixed inputs (c4_copy at n ∈ {0, 3, 15}: 2·cell[n]; c5_diff with cell 5 = 0 at n ∈ {0, 3, 5, 9, 16}: min(n, 5)). c5_cross is REJECTED for "two regions" and c5_wide for its i32 cells, in every mode. | check_t_strlcpy.py | any other outcome | blind |
| SL3 | **strlcpy** on the new T: ACCEPTED in the 4 layer modes, with osrc, src.addr and dst.addr as moving slots (osrc's region src). REFUSED in the 4 default modes at `add i64 %3, -1` (no nsw), the countdown. | T's ACCEPTED/REJECTED lines | another refusal, or a mode accepted that should not be | blind |
| SL4 | **Byte-identical elsewhere:** `diff_t_versions.py` (f66750d's T against the new T) over its population, with probes/strlcpy excluded as row 531 excluded probes/adler: **0 differ**. `check_t_movechk.py --census` still reads **0 mismatches**, with probes/strlcpy now in its population. | the tools' summary lines | any run differs, or a census mismatch | blind |
| SL5 | **The differential:** `tools/diff/run_diff_strlcpy.py` (new; native strlcpy from object-STRLCPY/strlcpy.c + main_strlcpy.c, clang -O0) against T's layer term under the reference interpreter. ~400 inputs: src a NUL-terminated string in a region of exactly its length + 1, dst a region of D cells, dsize ≤ D. The return value AND every dst cell agree on **every input**, with and without `--movechk`. MUTANT (C5 reads the left operand's offset only, a one-line sed): the return differs on every input where src − osrc ≠ 0 at the return, which is every input. | the tool's counts | any disagreement, or the mutant agrees anywhere it should not | blind |
| SL6 | T's change is at most 40 lines of tools/llvm2s1.py, excluding a selftest arm (A19) that carries SL2's fixtures. The selftest reads `0 arms failed`. | `git diff --stat`; `--selftest` | more than 40 lines, or a failed arm | blind |

## What would show this file wrong
A score taken against a fixture, tool or T that was not committed before its run, or a figure that does not re-drive from them.
