# PREDICTIONS-CARES-WHOLE-S3C-2B — STATUS-vir row 792 S3c-2b: blocks 15–18, the "." name and q + 12 (pinned before its build)

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## The objects
- **`tools/mk_cares_whole_s1.py --s3c2b`**, a new mode. Every other mode's output is unchanged (`cmp` 0 each). It reads from
  T, and refuses anything else:
  - jumps: b15 → {16, 18}, b16 → {17, 18}, b17 → 18, b18 → 19;
  - slot changes: b17 → 18 changes `name.addr` alone, b18 → 19 changes `q` alone, and no other jump changes a slot.
- **`Brownfield/GreenCaresWholeJS3c2b.lean`** holds `dotW`, in CPS, from b15 (name.addr = 0, q = 0) to b19:
  - name.addr becomes 1 exactly when the name is "." (byte 0 is 46 and byte 1 is 0), and 0 otherwise; q becomes 12;
  - the heap passes through unchanged: block 18 only probes it;
  - three `ite_cases` leaves, using `rd_dot`, `sext8_eq` and `sext8_ne` (the label loop's own helpers) and `vrunVWSP` (S3c-2a);
  - premises: name's byte facts, and `byt name fn 0 = 46 → 1 < Ln` (S4 derives it from NoZ).
- **`Brownfield/GreenCaresWholeJS3c2bRed.lean`** holds two mutants:
  - `dotW_m2`: the "." case claims name.addr = 2;
  - `dotW_nobyte`: no byte facts, so the stepper stops at block 15's poison join.

## Predictions
| id | prediction |
|---|---|
| WS3C2B-1 | Both generated files equal a fresh regeneration (`cmp` 0). The other five modes' files still do. |
| WS3C2B-2 | bf-740, `PRIO=P2 ./logged-build.sh bf-740 Brownfield.GreenCaresWholeJS3c2b`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. `not_dec_true'` and `dotW` print axioms within the standard three. |
| WS3C2B-3 | bf-741, `PRIO=P2 ./logged-build.sh bf-741 Brownfield.GreenCaresWholeJS3c2bRed`, ends with `saltbuild EXIT≠0` and exactly 2 errors: `dotW_m2` at :45 (the "." leaf's `exact`) and `dotW_nobyte` at :68 (its first `ite_cases`, where the stepper stopped at the poison join). There is no error on any other line. |
| WS3C2B-4 | 2 object logs: green at the first build. Priced 2–5. |
| WS3C2B-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |

## ADDENDUM 1 (after bf-743's green, BEFORE any build of the red file)
- WS3C2B-2 failed as pinned. bf-740 was red (1 error): the poison join's simp takes `name + (0 + 0)` all the way to `name`,
  and the byte facts named only `name + 0` and `name + (0 + 0)`. A third form, `fn name`, was added.
- bf-742 was then red with 4 errors: `simpa` would not identify `Width.w8.n` with `8`, so `Width.n` joined those four simp sets.
- bf-743 is green. bf-741 was never run.
- My sed for the second fix also matched two identical lines in the S3c-1 strlen template. They were reverted before any
  build, and all twelve files of the six modes regenerate `cmp` 0.
- The red file's lines moved by +2 (the added fact). **WS3C2B-3' (replaces WS3C2B-3):** bf-744,
  `PRIO=P2 ./logged-build.sh bf-744 Brownfield.GreenCaresWholeJS3c2bRed`, ends with `saltbuild EXIT≠0` and exactly 2 errors:
  `dotW_m2` at :47 and `dotW_nobyte` at :70. There is no error on any other line.
