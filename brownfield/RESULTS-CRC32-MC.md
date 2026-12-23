# STATUS-vir row 561: zlib crc32_z on T's PROBED term — results against PREDICTIONS-CRC32-MC (315efff), STAGES 1 (safety) AND 2 (value)

Stage 1 written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`; stage 2 by the 125th. The order:
- the predictions 315efff;
- the term TL_crc32_mcj.lean and the proof GreenCrc32MC.lean f1c16f1;
- bf-192 red (the macro), the fix, then bf-193 GREEN (a3c1453);
- CM5 pinned, then bf-194;
- stage 2: GreenCrc32MCV.lean committed (f7f0d09), then bf-195 GREEN at the first build (3b32b22);
- CM2-R pinned with RefuteCrc32MC.lean (086f4f3), then bf-196 RED against the pin (d2b2253, the miss recorded), the fix (a5988e6),
  then bf-197 GREEN (748dc12).

**Stage 2:** `Brownfield.CMV.crc32_mcj_value` is **GREEN** (bf-195, `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, the first
build), on `[propext, Classical.choice, Quot.sound]`. zlib's ORIGINAL crc32_z over T's probed term computes the bitwise CRC-32 of
buf[0, len) continuing from crc, and both regions are unchanged, under hlen and hinit (the global's region holds the term's own
emitted initializer, T's C3). GreenCrc32V's six block lemmas carry over FatM with row 556's invariants, unchanged: the probes change
no value. The red (CM2-R, bf-197): without hinit the claim is FALSE, by T's own S1 run of the probed term at the zero table.

**Stage 1:** `Brownfield.CM.crc32_mcj_safe` is **GREEN** (bf-193, `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, built in
19 s), on `[propext, Classical.choice, Quot.sound]`. zlib's ORIGINAL crc32_z is memory-safe at L2 over T's probed term (`--movechk-join`,
row 558). Every `*buf++` is checked by the term itself against C's one-past-the-end rule, 9 probes in all. It rests on hlen alone and
is value-free. (At stage 1, CM2 was OPEN. Stage 2, above, closes it.)

## Scored
| id | result | verdict |
|---|---|---|
| CM1 | `crc32_mcj_safe (crc len b g) (Lb) (fb fg) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) : Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCrcM crc b len g) (PostM b g Lb fb fg)`: the same statement as row 557's crc32_safe, over the probed term, on the three axioms. | **HOLDS** |
| CM2 | `crc32_mcj_value (crc len b g) (Lb) (fb fg) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_mcj_crc_table_init.getD j 0) : Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCrcM crc b len g) (PostCV b g Lb fb fg (crc32Val crc fb b (BitVec.ofInt 64 len).toNat))`, GREEN at the first build (bf-195), on the three axioms. It is row 557's crc32_value statement over eCrcM. The one difference is disclosed: hinit names the PROBED term's emitted initializer (T writes it as `tl_crc32_mcj_crc_table_init`), and `mcj_init_eq` shows it is row 557's list by `rfl`, so the two readings of "the same statement" coincide. The invariants are row 556's (no value-dependent split). CM2-R (the red, below) shows that hinit is needed. | **HOLDS** |
| CM3 | One rule, `letP` (L2's `letE_rule` with the bound term's postcondition its precondition), applied by a local step `vstepM`. That step is vstep, then ldR with and255, then letP, then `ret_rule'` for the probe's `ret 0`. Each probe's test (o' = o + 1 ≠ 0) is decided by the stepper. Its load is bounded by omega from the invariant, like the byte load after it. 0 library lines: GreenCrc32MC.lean and TL_crc32_mcj.lean are the only new Brownfield files. | **HOLDS** |
| CM4 | **376 lines** (GreenCrc32MC 151, GreenCrc32MCV 148, RefuteCrc32MC 77, counted by `wc -l`) and **6 builds** (bf-192 to bf-197, each `ticket P2` on committed sources). Within ≤ 400 and ≤ 8. | **HOLDS** |
| CM2-R | (pinned in attempts/CRC32V-REDS.md before its run) Brownfield/RefuteCrc32MC.lean, RefuteCrc32V's route over the probed term. `zrunM`: T's S1 run of `tl_crc32_mcj 0 0 1 1` on `wst [0] 256` (buf one cell 0, the table 256 zeros) finishes with **0xff000000** at fuel 300. The fuel came from T's interpreter, which finishes this input in 91 steps (V1's 87 plus the tail's one probe). Then `crc32_mcj_value_refuted_zero_table`, `mcj_value_noinit_false` (CM2's statement with hinit dropped is false), and the control (CM2's instance under hinit returns 0xd202ef8d). Pinned GREEN; **bf-196 was RED** (ONE error at :23, `lift_mcj`'s `rfl`, "maximum recursion depth"). With `set_option maxRecDepth 200000` on lift_mcj, **bf-197 is GREEN**, each declaration on the three axioms. | **MISSED, then GREEN** |
| CM5 | attempts/Crc32MCMutB.lean (tools/mk_crc32mc_reds.py: hlen ≤ Lb + 1) gives **ONE error, at :146:62**, "omega could not prove the goal" (m0's `len ≤ Lb`), as pinned (bf-194). | **HOLDS** |

## What happened
- **bf-192, red, 3 errors:** `vstepM`'s `first` alternatives were split across a line, which is a parse error (:56). The errors at
  :87 and :98 (a mismatch, a heartbeat timeout) were downstream of the missing tactic. Rewritten in Stepper's
  one-alternative-per-line layout, bf-193 was green.
- **Disclosed, a gate slip:** bf-192's log went into its local commit with one home path (a LEAN_PATH trace). The count ran AFTER
  the add, in the same command, instead of gating it. The commit was AMENDED with the log redacted within about a minute, and was
  never pushed. Every later log commit puts the count before the add, as an exit.
- **Stage 2's step** is a local macro `vstepMV`, one alternative per line: vstepV, then ldR with and255, then letP, then `ret_rule'`
  for the probe's `ret 0`. Like vstepM it adds no rule: letP is CM3's one rule, and Stepper, StepperV and every earlier Green* file
  are unchanged. The probes' tests were decided inside vstepV from `o = j`.
- **bf-196, the pin missed:** the pin said GREEN. It was copied from RefuteCrc32V's shape, where `lift_crc` needs no option, without
  measuring the probed term's depth against V1's. The error is at the command (column 0). The three later declarations printed clean
  axioms with no sorryAx, so `lift_mcj` was added before the limit was hit. The fix is the option RefuteAdler and RefuteP carry,
  on that one declaration. It was recorded in attempts/CRC32V-REDS.md and committed before the fix and its build.
- eCrcM_eq's right-hand side and mRet were written by adapting GreenCrc32's lines. Before the first build, both were checked
  byte-EQUAL to splice_entry.py's and splice_default.py's output for TL_crc32_mcj (a script compare, not by eye).

## Limits
- The probed term's link to the C is T's translation, as for every term here.
- C3 (the global's initializer) does not enter safety. It enters CM2 as hinit, an assumption about the loaded image that T states
  and no proof here discharges.
- The value is partial correctness: a run that finishes returns the CRC (`Triple` is partial). Termination is not claimed.
- CM2-R refutes one instance, at one witness (len 1, the zero table). It shows that hinit carries weight. It does not measure how
  wrong a near-miss table would make the value.
