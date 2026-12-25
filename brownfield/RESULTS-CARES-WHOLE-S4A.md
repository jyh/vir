# RESULTS-CARES-WHOLE-S4A — STATUS-vir row 792 S4a: the whole's exact tail, proved and scored

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S4A, pinned at
e7e7444 before any build of its objects. Two object logs: bf-756 (EXIT=0) and bf-757 (EXIT=1, the red as predicted).

## Verdict: 5 of 5 HOLD, at the first build
- `w52X` and `w52nX` step block 52 and READ BACK its 255-byte test. H53 receives `271 < q` (`282 < q` when max_udp_size ≠ 0),
  H54 its negation, and each receives buflen = `BitVec.ofInt 64 (q - 0)`.
- `w54X` steps block 54 exactly. H55 receives retval = 0, `*bufp := 1` and `*buflenp := (setWidth 32 buflen).toNat`.
- The tools: `rdCap0` and `rdCap11` read the test back as a `decide`, and `bl32` reads the stored length back as q (q < 2^32).

| id | verdict | the measurement |
|---|---|---|
| WS4A-1 | **HOLDS** | Both files regenerate `cmp` 0, and so do the other eight modes' 16 files (18 of 18). |
| WS4A-2 | **HOLDS** | bf-756: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 timeout lines. `rdCap0`, `rdCap11` and `bl32` print [propext, Quot.sound]; `w52X`, `w52nX` and `w54X` print [propext, Classical.choice, Quot.sound]. |
| WS4A-3 | **HOLDS** | bf-757: `saltbuild EXIT=1`, exactly 5 errors, each an `Application type mismatch`, and 0 timeout lines. They sit at :23:38 and :24:19 (`w52X_flip`), :34:38 and :35:39 (`w52nX_off`), and :44:12 (`w54X_cell0`). The first reads `decide (271 < q) = true` against `(decide ¬271 < q) = true`. |
| WS4A-4 | **HOLDS** | 2 object logs. |
| WS4A-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR e7e7444^..e7e7444` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. The pin is the last object commit. |

- WS4A-3 is the control on S3c-2d's finding. Each mutant here differs in a proposition or a cell value, not inside a heap list,
  so each failed as a cheap mismatch at its leaf. Every leaf of `w52X_flip` and `w52nX_off` reported its own error. Nothing
  timed out.

## What S4 now has, and owes
- Every block of the whole is proved, and the tail is exact.
- S4b, the spec side:
  - `lc s ≤ |s|`, hence `|(encW s).1| ≤ |s| + 2` (from GreenCaresRelA1's `relA1_main`), which gives the room each block asks;
  - the header, name, type, class and OPT bytes against `qbytes`;
  - the 255-byte test against `query`'s length condition.
- S4c: the composite, from w0W's entry to w55, against `CWS.query`, the cells by `Function.update_idem`.
