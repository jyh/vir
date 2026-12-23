# PREDICTIONS-CARES-WHOLE-S3A — STATUS-vir row 792 S3a: the --gep-chain probe, stepped (pinned before its build)

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why S3 starts here (measured, no Lean)
`tools/cares_whole_s3_census.py` (logs/cares-whole-s3-census.out, commit 748933d) reads each of the 27 blocks no proof covers yet
(b0–b18, b46–b53) and classes every shape against the stepper rules that exist. Every shape has a rule but one: T's
`--gep-chain` probe, `letE (ite (o' = 0) (ret 0) (letE (ret cap) (load [cap, o' − 1]; ret 0))) rest`, with **12 sites in b13,
b14, b46 and b51**.
- Its test is FALSE wherever the moved offset is not 0, so its else arm runs: an in-bounds load whose value is discarded.
- `letIteT_rule` steps only a TRUE test. No block loads from a cell.

## The objects
- **`Brownfield/S2B/StepG.lean`** (hand-written, generic) holds:
  - `letIteF_rule`, `letIteT_rule`'s twin for a FALSE test, its arm proved to return `int 0` and keep P;
  - `vstepVWF h`/`vrunVWF h`: `vstepVW`, then `letIteF_rule`, its test closed by `simp … <;> vomega` and its arm stepped by
    `vrunVW h` in a FOCUSED sub-proof closed by `ret_rule'`.
- **`tools/mk_cares_whole_s1.py --s3a`**, a new mode. Its default output is unchanged: both S1 files `cmp` 0. It reads b13 from T
  and refuses unless the block jumps to {14, 15}, stores twice to call and probe-loads twice from call (dry: as stated).
- **`Brownfield/GreenCaresWholeJS3a.lean`**: `w13` under `vrunVWF`. Block 13 stores QDCOUNT's two bytes at q + 4 and q + 5,
  each after its probe at q + 3, then branches on max_udp_size to 14 or 15, in CPS with hypotheses `0 ≤ q` and `q + 5 < Lc`.
- **`Brownfield/GreenCaresWholeJS3aRed.lean`**: `w13_W` under `vrunVW` (the control), beside `w13_green` under `vrunVWF`.
- `open_census.py`: 0 findings over the three files.

## Predictions
| id | prediction |
|---|---|
| WS3A-1 | The two generated files equal a fresh regeneration (`cmp` 0), and the S1 pair still does. |
| WS3A-2 | bf-709, `PRIO=P2 ./logged-build.sh bf-709 Brownfield.GreenCaresWholeJS3a`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. `letIteF_rule` and `w13` print axioms within the standard three. |
| WS3A-3 | bf-710, `PRIO=P2 ./logged-build.sh bf-710 Brownfield.GreenCaresWholeJS3aRed`, ends with `saltbuild EXIT≠0` and exactly ONE error, in `w13_W`, at its `refine ite_cases` line (the stepper stops at the first probe, so the goal there is a `letE`, not an `ite`). `w13_green` carries 0. |
| WS3A-4 | 2 logs, the first of S3's priced 4–12. |
| WS3A-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists EXACTLY the pre-existing file the pin modifies: `brownfield/tools/mk_cares_whole_s1.py`. |
