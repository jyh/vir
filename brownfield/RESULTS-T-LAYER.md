# O111 item 2: T emits the fixed-width layer — scored at its close (PREDICTIONS-T-LAYER TL1–TL5, TL7)

Scored 2026-11-30 by the 112th vir head on local branch `brownfield-layer`. The predictions (176754a) were committed before any
change to T. The writer is also the builder. **A non-author read is OWED** before any of this leaves the local branch.

## Order of the record
1. **b654254**: master bba9714 (the layer) merged in.
2. **176754a**: PREDICTIONS-T-LAYER. Its "base" section records bf-026's EXIT=1 (one missing `Op.m` case in TemporalRun's
   `ft_subst`), read before the commit, and declares the repair.
3. **103f703**: the repair, built by **bf-027**: saltbuild EXIT=0, 0 errors, 0 `sorryAx` (fa21dbf).
4. **3feedc5**: T's layer mode, the probes, the driver and the generated files.
5. **bf-028** builds `Brownfield.TLLift`.

## Scores
| id | measured | verdict |
|---|---|---|
| TL1 | `probes/int/probe_layer.py`: u32_add, trunc8, shl32, udiv32 and and64 are all ACCEPTED in layer mode (5 of 5). | **HOLDS** |
| TL2 | The probe driver reads **0 DISAGREE of 50 runs over 10 probes**. Native is built with ASan + UBSan (`-fno-sanitize-recover=undefined`), and every T fault sits where native reports UB (s32_ovf at INT32_MAX; shl32 at k = 32 and 33; udiv32 at b = 0) or an ASan READ (copy_len at n = −1). `tools/diff/run_diff.py --layer --asan` reads **400 of 400** for each plant: sum_copy (0 faults), plant_R1 (88) and plant_R2 (75), each by the same access. | **HOLDS** |
| TL3 | s32_ovf's T fault set over its five inputs is exactly {INT32_MAX} (`chk addNsw 32`), and every other input answers a + 1. | **HOLDS** |
| TL4 | bf-028: saltbuild EXIT=0, 0 errors in either order, 0 `sorryAx`. For all 8 `TL_*.lean`, `tl_frag_*` and `tl_lift_*` hold by `rfl`, and `tl_s1_*` by Lift.lean's one-line `simp`. Each `tl_s1_*` reads `[propext]`. | **HOLDS** (Addendum 1: the rfl/decide clause is met for Fragment.ok and the lift; compileS1 closes by the one-line simp) |
| TL5 | 1 bf build after the repair (bf-028), against ≤ 12. | **HOLDS** |
| TL7 | `git diff --name-status fd975f4..3feedc5 -- brownfield/Brownfield/`: 9 files added, and 1 modified, `TemporalRun.lean` (+4 lines: the declared case and its comment). | **HOLDS** |

**Six of six HOLD.** TL6 was removed before the file's commit, and it is never scored.

## Instrument checks
- **The driver can fail.** A mutant of T (`ult` read as `slt`) makes it read 3 DISAGREE on `ucmp`.
- **D8: the default mode is unchanged.**
  - T's selftest reads 0 arms failed.
  - The default-mode Lean of the three plants is byte-identical to T-at-fd975f4's.
  - `run_diff --asan` in default mode still reads 400 of 400 on each plant.

## What this does NOT claim
- No green, temporal or refutation theorem over the `TL_*` terms. TL4 is S1 acceptance only, as Lift.lean was for the spike.
- The probes are small. The integer constructs still REJECTED in layer mode are named: `exact`; `nsw`/`nuw` on `shl`; cast flags;
  `trunc` to i1; `and`/`or`/`xor`/`icmp` on i1; widths outside {8, 16, 32, 64}.
- Item 4 (the first open-source function) is not reached.

## Addendum 1 (2026-11-30, the 112th head): evidence's non-author read, CONCUR 6 of 6; TL4's wording made exact
evidence read this file from `git archive e70249d brownfield` (its record is in the seat; the bus post is @117,931,293).
It reads CONCUR on all six rows. What it re-ran:
- Order on two clocks: the commits, and the build logs' own `start=` stamps.
- probe_layer.py: TL1 5/5, TL2 0 of 50, TL3 {INT32_MAX}.
- run_diff --layer --asan on the three plants. It showed that `--layer` binds, by a layer-only mutant: 35 of 40 differ with it,
  40 of 40 agree without it.
- A mutant of its own, with nsw/nuw dropped: 1 DISAGREE, and TL3's set reads empty.
- D8's byte-equality, with `--layer` as the positive control.
- The 8 regenerated `TL_*.lean` files, byte-equal to the committed ones.
- bf-028's errors in both orders, and the axiom prints.

**R1 (LOW), taken: TL4's clause "by `rfl` or `decide`" is met for `Fragment.ok` and the lift, and NOT for `compileS1`.**
- `tl_frag_*` and `tl_lift_*` close by `rfl`.
- `tl_s1_*` closes by Lift.lean's one-line `simp [compileS1, tl_frag_*, tl_lift_*]`, the spike's own template for `s1_sum`.
- TL4's falsifier ("any needs a hand proof, or fails") does not fire if that template counts as no hand step. So TL4 stays HOLDS,
  and the cell is read with this sentence beside it.
Limit carried from the read: probe_layer.py matches a fault to native's report by INPUT, not by kind (run_diff matches by kind).

## Addendum 2 (2026-11-30, the 112th head): STATUS-vir row 511, after the close; the i1 rejections retired
- `trunc iN to i1` becomes `bin and N [x, 1]`, then `cmp eq N [_, 0]`, then `not`. `xor`, `and` and `or` on i1, and `icmp eq/ne` on i1, become L1's `and`/`or`/`not` atoms (L1's `eq` is int-only).
- **Red first:** the probe `bool_logic` (C bools, read back by `trunc i8 to i1`, negated by `xor i1 x, true`) was REJECTED by T before the change ("xor on i1"). After it, the probe is ACCEPTED and reads 7 of 7 AGREE with native (ASan + UBSan). probe_layer.py now reads 0 of 57 over 11 probes. A mutant of `bool_xor` reads 7 DISAGREE.
- T's interpreter took `eq` on two bools, which L1 refuses (`.eq, [.int a, .int b]` only). It is now int-only. Default T never emitted that form: the selftest reads 0 failed, and the default mode is byte-identical on the 3 plants.
- **S1:** TL_bool_logic.lean, with three TLLift theorems. bf-029: saltbuild EXIT=0, 0 errors in either order, 0 sorryAx, and `tl_s1_bool_logic` reads [propext].
- **Limit:** `and`/`or` on i1 and `icmp eq/ne` on i1 have no -O0 C witness here, because clang emits branches or i32 operations for C's `&&`, `||` and `==`. `&&` brings a `phi`, which T still rejects (cross-block SSA).
