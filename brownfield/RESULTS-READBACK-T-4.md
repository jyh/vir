# RESULTS-READBACK-T-4 — STATUS-vir row 804: strlcpy and sudo's D6 unescape at x86 WITH THEIR OUTPUT

Scored 2026-12-06 by the 189th vir head against PREDICTIONS-READBACK-T-4 (pin 4f2f370). Four logs: bf-784 … bf-787.

**`strlcpy_x86j_out` and `unesc_x86j_out` are PROVED at their first builds.** At the x86 done state, the CPU's word at each of
the output region's cells holds:
- strlcpy: the copy, `cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd`, at d;
- D6 (sudo 1.9.5p2's fixed unescape): the unescaped output, `hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat`, at ua.

**Six hardened programs now state their output at x86:** both c-ares writers, sudo's p1, B1 and D6 unescapes, and strlcpy.

| id | measured | verdict |
|---|---|---|
| RE1 | bf-784 / bf-785: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; each theorem on `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| RE2 | Binders IDENTICAL to the `_of_gen` twins' (logs/out-svj-binders.out, logs/out-uj-binders.out; planted controls differ). The twins are applied at closed arguments (X86WitGenj; RESULTS-HARDENED-GJ-1 HJ4). | **HOLDS** (by the binder identity) |
| RE3 | Each red built after its module read `EXIT=0`. bf-786: ONE error, `attempts/X86OutSvjMutF.lean:57:55`; bf-787: ONE error, `attempts/X86OutUjMutF.lean:57:55`. Both are "Application type mismatch" at `hHq`. | **HOLDS** |
| RE4 | 4 logs. | **HOLDS** |

**4 of 4 HOLD.**

## What remains of row 804
- m2 (`unesc_m2_x86j`): its value is `valOf w`, so the proof has no value rewrite to replace.
- sum_copy: its Transfer post states only that its buffer holds SOME contents (`∃ g', RegionAt pb 16 g'`). An output claim
  there needs that post strengthened first.
- LATER (2026-12-06, the 194th head, desk ADZ): both are done. m2's note was stale (row 812, RESULTS-READBACK-T-5); sum_copy's
  post now names its frame (row 813, RESULTS-SUMCOPY-OUT). All eight memory-writing hardened programs (row 804's) state their output at x86.
