# RESULTS-READBACK-T-2 — STATUS-vir row 804, first program: c-ares 1.12.0's writer at x86 WITH ITS OUTPUT

Scored 2026-12-06 by the 189th vir head against PREDICTIONS-READBACK-T-2 (pin b63ae3b). Two logs: bf-774, bf-775.

**`Brownfield.S2BX.cares_fixed_x86j_out` is PROVED at its first build.** Both c-ares writers, the vulnerable 1.11.0
(row 803) and the fixed 1.12.0, now state at x86 that the CPU's memory holds the encoded name in their output region, beside
the return code.

| id | measured | verdict |
|---|---|---|
| RC1 | bf-774: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; `cares_fixed_x86j_out` on `[propext, Classical.choice, Quot.sound]` (log line 2861). | **HOLDS** |
| RC2 | Binders IDENTICAL to `cares_fixed_x86j_value`'s (logs/out-fj-binders.out, a planted control differs), which reads GROUNDED (logs/ground-brownfield-x86-hardened-0c14b48.out line 4). | **HOLDS** (by the binder identity) |
| RC3 | bf-775: `saltbuild EXIT=1`, exactly ONE error, `attempts/X86OutFjMutF.lean:62:55`: `hHq` has `… = some (put q0 (enc (bsR name fn z 0)).1 fq (q0 + ↑i))`, expected `… = some (fq (q0 + ↑i))`. 0 in the other order. | **HOLDS** |
| RC4 | 2 logs. | **HOLDS** |

**4 of 4 HOLD.** The program-agnostic generator (tools/mk_x86_out_writer.py) needed no hand edit for this writer.

## What remains of row 804
strlcpy, sum_copy and the unescapes. The generator assumes a writer's post, `put q0 (enc …)` on the right of a `∗`. For each,
first read its Transfer stage: whether it states its final store, and in what form.
