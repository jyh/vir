# RESULTS — STATUS-vir row 722 cares_count stage 0b: the count value port onto its `--cap-var` term (PREDICTIONS-CARES-COUNT-CV, pinned 06f2ae1)

Scored by the 169th vir head on local branch `brownfield-layer`. The order:
1. the pin, with the wrapper and the reds tool (06f2ae1, 14:07:49); NO engine change;
2. the generated GreenCaresCountCvV.lean (byte-equal to the pin's dry text) and the two reds, committed before any build (7fd69fc);
3. bf-423 green, then the reds bf-424 and bf-425.

**`Brownfield.KV.cares_count_cv_value` is GREEN at the first build** (bf-423: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`, 0 warnings in the port; GreenCaresCountCvV 1.0 s). It is row 709's `cares_count_value` with `eCount name` read as
`eKv' name := (eKv).subst 0 (.const (.cap name))`: c-ares 1.11.0's VULNERABLE count over T's `--cap-var` term, closed by name's cap.
`eKv'_eq` is on [propext]; `cares_count_cv_value` and `k1` on the three axioms. vrunV took the 7 inserted letE with the source's text.

## Scored
| id | measured | verdict |
|---|---|---|
| KV1 | `kv_chain`, the length `example` (10) and `kv_default` (against the source's `dRetK`) close by `rfl` in bf-423. | **HOLDS** |
| KV2 | `eKv'_eq` by `rfl` on **[propext]**. | **HOLDS** |
| KV3 | GREEN with the SAME tactic text (the 13 renames only). `git diff --name-only --diff-filter=MDR 06f2ae1..HEAD -- '*.lean' tools/` lists 0 files: no library, source, stepper or engine edit. | **HOLDS** |
| KV4 | **1 build to green** (≤ 2), `ticket P2` on all three, committed sources. `--check` 1 of 1 identical after the builds; one commit on the file. 1.0 s / 1.8 s (bf-389) = 0.6× (≤ 6×). | **HOLDS** |
| KV5 | bf-424 (line 181): `saltbuild EXIT=1`, **TWO errors, both on eKv'_eq**: **:184:0** "Not a definitional equality" and **:187:176** "Type mismatch"; 0 in cares_count_cv_value. | **HOLDS** |
| KV6 | bf-425 (lines 181, 187): `saltbuild EXIT=1`, **ONE error, at :201:17**, "Application type mismatch": the last `rfl` of the two-line `refine jKv (k1 …) rfl rfl`. eKv'_eq green; 0 in the block lemmas. | **HOLDS** |

**6 of 6 HOLD.**

## Reading
- The second parameterless port needed NO engine change: the two changes made for cares_size_fixed (a parameterless entry; a
  mid-body `open`) carried it as they were built to.
- Every red site was derived from the dry text before the run, the docstring-line rule included, and each held.

**Next:** stage 1 (TYPED) for cares_count, from this row's TypedZv (one cap, no parameters, store-free); the result is `bits 32`.
