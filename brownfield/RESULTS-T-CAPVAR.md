# STATUS-vir row 564: T's opt-in `--cap-var` — results against PREDICTIONS-T-CAPVAR (2e2ba2c)

Written 2026-12-01 by the 125th vir head on local branch `brownfield-layer`. The order:
- the predictions with the HEAD census (2e2ba2c);
- RED FIRST: the flag plumbed with a STUB pass and arm A22 (603ff74), and the selftest on that T (logs/t564-selftest-stub.out);
- the pass, its checks, the generated term and the TC5 probe (855bff1);
- bf-199 and TC4's A18 half (5d54bcf).

**What `--cap-var` does** (tools/llvm2s1.py `cap_var`, applied after translation, off by default):
- every cap constant `('cap', 'ARG_n')` becomes the Γ₀ variable `CAP_n`;
- every memory op whose cap operand is not a variable binds it first: `letE (ret <operand>) cv_k (letOp op [var cv_k, …] …)`.

T's AST is named, so no other operand moves. The interpreter resolves a `CAP_` name from its arguments after every local.
`lean_file` makes the caps Γ₀ (the first-seen cap outermost), drops them from the def's Int parameters, and names Γ₀'s order in the
header. This is the shape S2's compiler lowers (CENSUS-S2B). It does NOT give a ⊢₂ typing: caps still ride in the dispatcher's state
tuple, and that is S2-B's.

## Scores
| id | measured | verdict |
|---|---|---|
| TC1 | Without the flag, the new T's output equals the T before this row (2e2ba2c) on every case: `diff_t_versions` default **272 runs, 0 differ**; `--wide` **656 runs, 0 differ** (re-run after the last edit); `--wide` plus crc32_z as a plant, **672 runs, 0 differ**. The control is a mutant with `capvar` defaulting on: **424 of 424** accepted runs differ (logs/t564-diff-wide-mutant-default-on.out). The plain regeneration of crc32_z is byte-equal to the committed TL_crc32.lean. The selftest is green: 0 arms failed. | **HOLDS** |
| TC2 | On the stub, the selftest failed exactly 4 arms, all A22, with the pinned counts: crc32_z_V1 and crc32_z, 2 cap constants and 18 non-variable operands, and with `--movechk-join` 2 and 27. No other arm failed. | **HOLDS** |
| TC3 | tools/capvar_check.py over all 21 .ll files: **64 of 64** accepted layer cases have 0 cap constants and 0 non-variable cap operands. They gain exactly one letE per memory op (**1,118 for 1,118**, the HEAD census's figure), and stripping the inserted letEs gives back the default program exactly. The control (one inserted letE bound to `int 0`) makes the strip compare fail, as it must. | **HOLDS** |
| TC4 | A22: crc32_z_V1's cap-var term equals the bitwise CRC-32 on A21's 42 inputs, in both join modes (84 runs). tools/capvar_interp.py: **96 of 96** runs agree with and without `--cap-var` (probes/movechk's 4 fixtures × 8 modes × movechk off, on and join). The control (the cap-var run on a shifted region) differs on 4 of 4. | **HOLDS** |
| TC5 | bf-199 (`saltbuild EXIT=0`, 0 errors in both orders): TL_crc32_cv.lean elaborates. Its def takes `(ARG_crc ARG_len)` only, and its header reads Γ₀ = `[CAP_crc_table, CAP_buf]`. At (0, 1), `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` decide `true` (`decide +kernel`, `[propext]`), and the control `Tm.wfB 1` decides `false`. | **HOLDS** |
| TC6 | TL_crc32_cv.lean is 20,549 B against TL_crc32.lean's 19,948 B: **1.03×**, within 1.25×. | **HOLDS** |

## What happened
- **The header was wrong once, and was fixed before the commit.** The first cap-var file said `@crc_table is the trailing argument
  ARG_crc_table`, which is false under `--cap-var`. That text now reads "the Γ₀ variable CAP_crc_table", and only in cap-var output.
  The wide census was re-run after the fix (0 differ). The crc32 plant run and the default-on mutant ran BEFORE the fix, which touches
  only cap-var output.
- **One printed line in capvar_check.py overclaimed** that its rejections were "the same as the default T rejects", which the tool
  never checks. It was reworded before its log was committed.

## Limits
- Γ₀'s ORDER is T's choice (the first-seen cap outermost). The VIR driver has one cap, so no precedent fixes the order for two.
- The crc32 L2 theorems (rows 555–561) are about the term WITHOUT `--cap-var`. Nothing here re-proves them over TL_crc32_cv.
- ⊢₂ is still not met: the dispatcher's state tuple holds caps (CENSUS-S2B route T-LET, its typing step).
- TC5 decides the tests at one tuple. `Tm.ok2` depends on the int constants being in range.
