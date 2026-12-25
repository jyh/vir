# STATUS-vir row 543 stage 3: the reds in the term — results against PREDICTIONS-SUDO-TRIPLE-3 (b5b621d)

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`. The order of commits:
- predictions, with T's interpreter steps and fuel 400 (b5b621d);
- the p1 and m1 terms generated (T at a41be8e, `--layer --no-default --movechk`), the witnesses generated from main_sudo.c
  (tools/sudo_stage3_wit.py → Brownfield/SudoWit.lean), and RefuteUnesc.lean, GREEN at its first build bf-156 (322784d);
- five reds pinned to their lines (3c3ed70), then bf-157.

## The result
`Brownfield/RefuteUnesc.lean` is **GREEN at its FIRST build** (bf-156, `saltbuild EXIT=0`, 0 errors in both orders, no sorry).
All 13 new declarations are on `[propext, Classical.choice, Quot.sound]`. The module elaborated in 2.9 s.

**The reds are in the term.** From a store that meets the precondition, the S1 run of T's term STICKS. So no triple holds for
that term, whatever the postcondition:
- p1 (sudo 1.9.5p1's loop, narrowed) on W1 (`\` NUL): stuck at the load of from[2], past from's NUL.
- p1 on W2 (`\` NUL `AAAAA`, size 2): stuck at to's probe of user_args[2], one past its two cells. **W2 meets the caller's sizing**
  (a zero at k = 1, k + 1 = 2 ≤ 2), so p1 overflows user_args even when it is sized from the same string. That is CVE-2021-3156's
  shape, in the term.
- m1 (the fix without `from[1] != '\0'`) on W1: stuck at from[2].
- m2 (the fix without its room checks) on W3 (`a` NUL, size 1): stuck at to's probe of user_args[1], one past its one cell.

**Against stages 1 and 2's statements** (`Stage1 t`, `Stage2 t` restate them for a term t; two `example`s check that
`unesc_fixed_safe` and `unesc_m2_safe` ARE those statements for p2 and m2):
- `stage1_false_p1`, `stage1_false_m1`: hsz and hnul do not make p1 or m1 safe (W1).
- `stage2_false_p1`: the caller's sizing does not make p1 safe (W2).
- `stage1_false_m2`: hsz and hnul without the sizing do not make m2 safe (W3).

With stages 1 and 2, the row's claim is now whole in the term:
- the fix (p2) is safe with NO sizing equation;
- without its room checks (m2) it is safe exactly as far as the caller's sizing goes;
- without `from[1] != '\0'` (m1) it is not safe on the CVE's own input;
- the vulnerable loop (p1) is not safe even under the caller's sizing.

**How the precondition is met (no store asserted):** the store is built from the empty store by L2's own operations.
- alloc Lf places from at cap 0, and alloc Lu places user_args at cap Lf.
- from's bytes are then written in order by `store`.
- Each step's assertion is the op triple's (`alloc_axiom`, `store_at`, under `op_frame`), used on the whole store with the empty
  frame (`op_run`). So `RegionAt 0 Lf ff ∗ RegionAt Lf Lu (fun _ => 0)` and WF are DERIVED.
- The two bases are read off `opStep` by `rfl`, never assumed.
- The kernel runs `runIR 400` from that same store.

## Scores
| id | measured | verdict |
|---|---|---|
| SR1 | **Four refutations close:** `p1_refuted_W1`, `p1_refuted_W2`, `m1_refuted_W1`, `m2_refuted_W3`, each for every Q, each by kernel evaluation (`decide`) of `runIR 400`. **Each sticks where T's table says.** The stuck state is a `load` whose operands evaluate to the table's (cap, index): (0, 2), (7, 2), (0, 2) and (2, 1). That is checked by `stuckLoadAt` inside the same `decide`. Each is on the three axioms. | **HOLDS** |
| SR2 | `p2_controls`: p2's term finishes (`done`) on W0, W1, W2 and W3 within 400, from the same `wst` stores. | **HOLDS** |
| SR3 | Two allocs, then from's cells written by L2's `store` (via `store_at`), with RegionAt for the updated function. **0 new store lemmas**: `store_at`, `alloc_axiom`, `op_frame`, `sep_comm` and `sep_ex_pure_left` are reused unchanged. **0 library file changes**: `git diff --name-status b5b621d 3c3ed70` shows only added files plus attempts/UNESC-REDS.md. **One difference from the words:** EVERY cell of from is written, zeros included, not only the nonzero cells. A zero written over alloc's zero leaves the same contents. The new lemmas (`op_run`, `wr_spec`, `wst_pre`, `regionAt_congr`, `sep_congr_left`, `agree_of_check`, `pre_of`) live in the stage-3 file. | **HOLDS** (with the difference stated) |
| SR4 | As above: `stage1_false_p1`, `stage1_false_m1`, `stage2_false_p1`, `stage1_false_m2`, against the statements `unesc_fixed_safe` and `unesc_m2_safe` prove (checked by the two `example`s). This is SI5(c) and SI6 in the term. | **HOLDS** |
| SR5 | **292 lines, above 120–260.** Of those, 45 are blank and 13 are `#print axioms`. **2 builds, below 3–8**: bf-156 green at its first build, and bf-157 (the reds). Each was `ticket P2`, on committed sources. | **FALSE as written** (lines over, builds under) |

**The reds (bf-157, pinned at 3c3ed70 before the run; attempts/UNESC-REDS.md):** `saltbuild EXIT=1` with **FIVE errors**, at
:11, :14, :17, :20 and :23, as pinned, and 0 anywhere else, counted in both orders. Each reads `decide` proved that the proposition
… is false, so the instrument evaluated each claim to false and did not fail for another reason.
- R6: the stuck check sees a finishing run (p2 on W1).
- R7: the location is read, not only stuckness (p1 on W1 at from[3]).
- R8: the fuel binds (10 steps is not enough).
- R9: the witness store matters (p1 from W0 does not stick).
- R10: the bytes check reads the bytes (93 for 92).

## Stage 3, whole
- **One file of 292 lines and 2 builds.** The price for stage 3 was 80–200 lines.
- **SR1–SR4 HOLD. SR5 is FALSE as written**, on both counts: the store construction took more lines than predicted, and the first
  build was green.
- No slips of mine in this stage:
  - the generated terms and the witness bytes came by script;
  - every error count used both needle orders;
  - both logs read 0 home-path lines before they were added.

## What this does NOT claim
- That T is correct. The refutations are about TL_unesc_mc, TL_unesc_m1_mc and TL_unesc_m2_mc as printed. A stuck S1 run is the
  term's fault, and that the C program faults is the native ASan matrix's evidence (row 541), not this file's.
- That the kernel's step counts equal T's interpreter's. They are different machines. Only the outcome and the (cap, index) of
  the stuck load are compared. Fuel 400 sufficed for every run, as the predictions pinned.
- Anything about the VALUE, overlapping buffers (the `∗` is separating), or anything outside the narrowed loop.

**What would show this file wrong:** a figure that does not re-drive from bf-156, bf-157 and the shas named; a red that is not
at its pinned line; a theorem statement that differs from the source at 322784d.
