# PREDICTIONS — STATUS-vir row 744 step 2: ground the S3.B compiler copies and the u32_add/land family (12 plain headlines)

Pinned 2026-12-05 by the 176th vir head on local branch `brownfield-layer`, BEFORE Brownfield/S2B/X86WitSfG.lean and
Brownfield/X86WitLand.lean exist and before any Lean for them. Both objects are written BY HAND; their two reds are generated
by tools/mk_ground2_reds.py (committed with this pin), and the reds' sites are fixed in a dated addendum after the objects exist
and before the reds are built.

## Why these twelve, and why the S3.B pair first
RESULTS-HARDENED-GS-1 ADDENDUM 1: the list's `compile_x86` and `compile_x86_proved` are brownfield's `S3.B` copies, applied
nowhere; and the census credits them, by text, with every QUALIFIED application of s3's originals. `land_x86_proved` and
`u32_add_x86_proved` each apply `S3.compile_x86_proved` (the original). So grounding the u32_add/land family ALONE would flip
the list's `compile_x86_proved` row to GROUNDED through that false credit. This step therefore grounds the S3.B pair by REAL
applications (at row 744 step 1's sum_copy witness) in the same commit, so no verdict in it rests on the text limit.

## Measured before the pin (not predictions)
- **bf-558** (attempts/X86WitSfProbe3.lean, `saltbuild EXIT=0`): sum_copy's eTyF 2 under the CHECKED lowering (`S3.ctxOf`,
  `S3.lower3`): **68,095** bytes (unchecked 67,969); the stub head **35** bytes under both (= laySc's stubRet 0x400023 − base0).
  `run₂` first returns at step **15** on (eL 1 1, ∅) with `bits 1`, and at step **3** on (eU 5, ∅) with `bits 6`.
- The census at b7aefde: plain **8 GROUNDED, 24 UNGROUNDED** (logs/ground-brownfield-x86-b7aefde.out); the ten u32_add/land
  rows, `compile_x86` and `compile_x86_proved` are all UNGROUNDED. The application chains (git grep at b7aefde, code lines):
  land_x86_run → land_x86_concrete → land_x86_proved' → land_x86_proved; land_x86_run11 → land_x86_proved';
  u32_add_x86_run → u32_add_x86_concrete → u32_add_x86_proved' → u32_add_x86_proved; u32_add_x86_concrete5 → u32_add_x86_proved'.

## The objects
- **Brownfield/S2B/X86WitSfG.lean** (namespace `Brownfield.S2BX`, imports X86WitSf): (G1) an `example` applying
  `S3.B.compile_x86_proved` at sum_copy's witness (G's arguments without `hsrc`, plus `sf_noFaultP`), its first conjunct taken at
  the run's finish; (G2) the checked lowering's code facts for eTyF 2 (`CSk`, `PSk`, `bytesSk_lt` < 2^40 by `decide +kernel`,
  `hbytesSk`, `stubSk`, `hcanonSk`; the two buffer needs are X86WitSf's) and an `example` applying `S3.B.compile_x86` there,
  its first conjunct at the run's finish.
- **Brownfield/X86WitLand.lean** (namespace `Brownfield`): the two source runs closed by `run₂` (cWL = (eL 1 1, ∅) and
  cWU = (eU 5, ∅), fuel 1000; `rfl`, `run₂_steps`, `rfl`), and four `example`s: `land_x86_run 1 1`, `land_x86_run11`,
  `u32_add_x86_run 5`, `u32_add_x86_concrete5 (s := cpuU) (driverCall_u _) rip_u`, each with `lay := fun _ => 0`,
  `m := fun _ => 0`.
- **Red 3**, attempts/X86WitSfGMutB.lean: X86WitSfG with ONE change, `bytesSk_lt`'s bound 2 ^ 40 → 2 ^ 16 (68,095 > 65,536).
- **Red 4**, attempts/X86WitLandMutU.lean: X86WitLand with ONE change, cWU's input eU 5 → eU 6.

## Predictions
| id | prediction |
|---|---|
| GG1 | `tools/open_census.py` over the two OBJECTS (no mutant in the population or the dry dir): **0 findings**. `tools/mk_ground2_reds.py --check`: EQUAL for both reds. |
| GG2 | **GREEN at the FIRST build** (one build, both targets): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; every `#print axioms` in the two files within [propext, Classical.choice, Quot.sound]. |
| GG3 | **Red 3**: exactly ONE error, at `bytesSk_lt`'s `decide` (line:column in ADDENDUM 1). **Red 4**: exactly TWO errors, each an application type mismatch at the `stepsWU` argument of one of the two u32 examples (line:columns in ADDENDUM 1); no error in the land examples. |
| GG4 | The censuses at the final commit: the plain list **20 GROUNDED, 12 UNGROUNDED, 0 OPEN**; a whole-line diff of its table against b7aefde changes EXACTLY 12 rows, each UNGROUNDED → GROUNDED: `compile_x86`, `compile_x86_proved` and the ten u32_add/land rows. The hardened list's table is byte-identical to b7aefde's (7 GROUNDED). |
| GG5 | Budget **≤ 5 logs** from bf-559 at P2. `git diff --name-only --diff-filter=MDR <this pin>^..HEAD -- '*.lean' brownfield/tools/` lists **0**. |

## What would show this file wrong
a premise of either S3.B theorem that sum_copy's witness cannot discharge (then the copy is vacuous there: a FINDING); a
family theorem whose closed application does not elaborate at its existing input; an axiom beyond the three; a red firing
elsewhere or a different number of times; any census row moving beyond the twelve; this file edited after the objects exist,
except the dated addenda.

## ADDENDUM 1 — the objects and the reds' sites (2026-12-05 13:58 PST, at 796f352, before any build of any of the four files)
- The objects are committed at **796f352**, by hand. Beside its two `example`s, X86WitSfG carries the same two closed
  applications as NAMED defs (`sfG_provedSc`, `sfG_checkedSc`) so their axioms are printed; red 3 does not reach them except
  through `hbytesSk`, which takes no error of its own. X86WitLand carries NO named copy: a `def` applying `u32_add_x86_run` at
  `stepsWU` would be a third site for red 4 (caught before the file existed in the tree, and removed), so its axiom prints are
  of the closed runs (`stepsWL`, `stepsWU`, `evWL`, `evWU`). `tools/mk_ground2_reds.py --check`: EQUAL for both reds, each
  `cmp`-equal to the scratch dry run; each red differs from its object in exactly one line.
- **GG1's census, measured now:** `tools/open_census.py` over the two objects, an empty dry dir: **0 findings** (index 4,635).
- **The reds' sites**, printed by the tool from the committed mutant text: **red 3** attempts/X86WitSfGMutB.lean **:47:2**
  (`bytesSk_lt`'s `decide`); **red 4** attempts/X86WitLandMutU.lean **:70:79** (`u32_add_x86_run`'s example) and **:72:106**
  (`u32_add_x86_concrete5`'s example), each the `stepsWU` argument.
