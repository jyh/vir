# STATUS-vir row 561: zlib crc32_z on T's PROBED term — results against PREDICTIONS-CRC32-MC (315efff), STAGE 1 (safety)

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`. The order:
- the predictions 315efff;
- the term TL_crc32_mcj.lean and the proof GreenCrc32MC.lean f1c16f1;
- bf-192 red (the macro), the fix, then bf-193 GREEN (a3c1453);
- CM5 pinned, then bf-194.

**Stage 1:** `Brownfield.CM.crc32_mcj_safe` is **GREEN** (bf-193, `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, built in
19 s), on `[propext, Classical.choice, Quot.sound]`. zlib's ORIGINAL crc32_z is memory-safe at L2 over T's probed term (`--movechk-join`,
row 558). Every `*buf++` is checked by the term itself against C's one-past-the-end rule, 9 probes in all. It rests on hlen alone and
is value-free. **CM2 (the value over the probed term) is OPEN:** it is the next head's first item.

## Scored
| id | result | verdict |
|---|---|---|
| CM1 | `crc32_mcj_safe (crc len b g) (Lb) (fb fg) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) : Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCrcM crc b len g) (PostM b g Lb fb fg)`: the same statement as row 557's crc32_safe, over the probed term, on the three axioms. | **HOLDS** |
| CM2 | Not attempted. The value file (GreenCrc32V's block lemmas over FatM, with vstepV beside letP) is the next head's. | **OPEN** |
| CM3 | One rule, `letP` (L2's `letE_rule` with the bound term's postcondition its precondition), applied by a local step `vstepM`. That step is vstep, then ldR with and255, then letP, then `ret_rule'` for the probe's `ret 0`. Each probe's test (o' = o + 1 ≠ 0) is decided by the stepper. Its load is bounded by omega from the invariant, like the byte load after it. 0 library lines: GreenCrc32MC.lean and TL_crc32_mcj.lean are the only new Brownfield files. | **HOLDS** |
| CM4 | So far 151 lines (GreenCrc32MC) and 3 builds (bf-192 red, bf-193 green, bf-194 the red). Within ≤ 400 and ≤ 8, with CM2 still to come. | **running** |
| CM5 | attempts/Crc32MCMutB.lean (tools/mk_crc32mc_reds.py: hlen ≤ Lb + 1) gives **ONE error, at :146:62**, "omega could not prove the goal" (m0's `len ≤ Lb`), as pinned (bf-194). | **HOLDS** |

## What happened
- **bf-192, red, 3 errors:** `vstepM`'s `first` alternatives were split across a line, which is a parse error (:56). The errors at
  :87 and :98 (a mismatch, a heartbeat timeout) were downstream of the missing tactic. Rewritten in Stepper's
  one-alternative-per-line layout, bf-193 was green.
- **Disclosed, a gate slip:** bf-192's log went into its local commit with one home path (a LEAN_PATH trace). The count ran AFTER
  the add, in the same command, instead of gating it. The commit was AMENDED with the log redacted within about a minute, and was
  never pushed. Every later log commit puts the count before the add, as an exit.
- eCrcM_eq's right-hand side and mRet were written by adapting GreenCrc32's lines. Before the first build, both were checked
  byte-EQUAL to splice_entry.py's and splice_default.py's output for TL_crc32_mcj (a script compare, not by eye).

## Limits
- The probed term's link to the C is T's translation, as for every term here.
- C3 (the global's initializer) does not enter safety. It enters CM2.
