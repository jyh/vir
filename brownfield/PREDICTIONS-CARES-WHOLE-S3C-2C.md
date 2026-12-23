# PREDICTIONS-CARES-WHOLE-S3C-2C — STATUS-vir row 792 S3c-2c: the entry block and ENOMEM (pinned before its build)

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## The objects
- **`tools/mk_cares_whole_s1.py --s3c2c`**, a new mode. Every other mode's output is unchanged (`cmp` 0 each). It reads from
  T, and refuses anything else:
  - b0 jumps to 1, and its memory is exactly the two out-cell stores (buflenp, then bufp);
  - b0's jump tuple, component by component: each is a slot (its binder) or a zero constant. The 13 it sets:
    - retval and len, buflen, w6, w6137 := 0;
    - the five `.addr` slots := their parameters;
    - q, name.addr and p := 0;
  - b5 jumps to 55, setting retval := 15 alone.
- **`Brownfield/GreenCaresWholeJS3c2c.lean`** holds, in CPS:
  - `w0W`: H1 receives T's initial state and both cells exact: `Function.update gB (bufp + 0) 0` and
    `Function.update gL (buflenp + 0) 0`;
  - `w5W`: H55 receives retval = 15.
- **`Brownfield/GreenCaresWholeJS3c2cRed.lean`** holds one mutant, `w0W_cell1`, which claims *bufp := 1 at the entry.

## Predictions
| id | prediction |
|---|---|
| WS3C2C-1 | Both generated files equal a fresh regeneration (`cmp` 0). The other six modes' files still do. |
| WS3C2C-2 | bf-745, `PRIO=P2 ./logged-build.sh bf-745 Brownfield.GreenCaresWholeJS3c2c`, is green: `saltbuild EXIT=0`, 0 errors, 0 `sorry`. `w0W` and `w5W` print axioms within the standard three. |
| WS3C2C-3 | bf-746, `PRIO=P2 ./logged-build.sh bf-746 Brownfield.GreenCaresWholeJS3c2cRed`, ends with `saltbuild EXIT≠0` and exactly 1 error, at :21 (`exact jWj H1`). |
| WS3C2C-4 | 2 object logs: green at the first build. |
| WS3C2C-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |
