# RESULTS — STATUS-vir row 744 step 2: the S3.B compiler copies and the u32_add/land family grounded (pinned e81ebec)

Scored by the 176th vir head on local branch `brownfield-layer`. The order: the probe bf-558; the pin with its red generator
(e81ebec); the objects and reds, committed before any build (796f352); ADDENDUM 1, the reds' sites and GG1's census (65f193f);
bf-559 (green); bf-560 and bf-561 (the reds); the logs (6d5efab); the censuses at 6d5efab. Red 3's abort was then re-pinned as
step 2b (PREDICTIONS-HARDENED-GS-2b, RESULTS-HARDENED-GS-2b); nothing in this file's pin was edited.

**Twelve more plain x86 headlines now have a closed application: the list reads 20 GROUNDED, 12 UNGROUNDED.** The thin-B
chain's `S3.B.compile_x86_proved` and `S3.B.compile_x86` are each applied at sum_copy's witness (step 1's store, layout,
machine and driver call), the checked one under its own lowering's code facts (68,095 bytes), each first conjunct taken at the
source run's finish; so the list's two compiler rows are grounded by REAL applications, and no verdict rests on the census's
text credit for s3's originals. The ten u32_add/land rows are grounded by four closed applications at their existing inputs
(a = b = 1, a = 5) on row 521's `cpuU`, the source runs closed by `run₂`.

| id | measured | verdict |
|---|---|---|
| GG1 | `tools/open_census.py` over the two objects (empty dry dir): **0 findings**, index 4,635. `tools/mk_ground2_reds.py --check`: EQUAL for both reds, each `cmp`-equal to the dry run and one line from its object. | **HOLDS** |
| GG2 | bf-559, the FIRST build (both targets): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all nine `#print axioms` lines within [propext, Classical.choice, Quot.sound] (`bytesSk_lt` on [propext]). | **HOLDS** |
| GG3 | **Red 4**, bf-561: `saltbuild EXIT=1`, exactly TWO errors, both "Application type mismatch", at **:70:79** and **:72:106**, the `stepsWU` argument of each u32 example; none in the land examples. **Red 3**, bf-560: `Stack overflow detected. Aborting.`, **saltbuild EXIT=134**, NO error line in either order: the falsified `decide +kernel` over the 68,095-byte program aborted instead of failing. | **FALSE AS PINNED** (red 3 aborted; red 4 HOLDS) |
| GG4 | `harness/headline_apps.py --sha 6d5efab`: plain **20 GROUNDED, 12 UNGROUNDED, 0 OPEN**; the whole-line diff against b7aefde changes EXACTLY the 12 named rows, each UNGROUNDED → GROUNDED (`compile_x86`, `compile_x86_proved`, land_x86_{proved, proved', concrete, run, run11}, u32_add_x86_{proved, proved', concrete, concrete5, run}); the hardened table byte-identical (7 GROUNDED). Outputs: logs/ground-brownfield-x86{,-hardened}-6d5efab.out. | **HOLDS** |
| GG5 | 3 logs (bf-559..561) against the bound 5. `git diff --name-only --diff-filter=MDR e81ebec^..6d5efab -- '*.lean' brownfield/tools/` lists **0**. (Step 2b then EDITS X86WitSfG, a file born in this step, under its own pin.) | **HOLDS** |

**4 of 5 HOLD; GG3 is false as pinned in its red 3 half.**

## The miss (mine)
A seat card (2026-12-03/04) records exactly this abort, twice, and its cure (an exact count by
`decide +kernel`, then the bound by `rw` and a small `decide`). X86WitSfG's `bytesSk_lt` was written as one big decision and
red 3 falsified it: the card was in my index and not applied at write time. The pin's red 3 is scored as it stands; step 2b
splits the bound and re-reds it cleanly.

## Limits
- One input per program (sum_copy n = 2; land a = b = 1; u32_add a = 5).
- `lay := fun _ => 0` and `m := fun _ => 0` in the family's applications: those statements quantify over both and their
  remaining premises do not read them, so any value closes them; the applications say nothing more about either.
- The census reads text: the two S3.B rows' lib m1 still include the two qualified applications of s3's original
  (TypedLand.lean:196, TypedProbeX86.lean:53); their GROUNDED verdict now also has a true source, this step's examples.
