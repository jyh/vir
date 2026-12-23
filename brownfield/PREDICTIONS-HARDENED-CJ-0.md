# PREDICTIONS — STATUS-vir row 750, crc32_z's stage 0: the HARDENED term, its SAFETY triple and its VALUE

Pinned 2026-12-05 by the 179th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any build of them (bf-636 and bf-637, the measurements, are attempts/ files built before this pin and committed with it).
DESIGN-CRC32-HARDENED (§3–5) prices the row at 12–16 logs (stage 0: 3–4). Template: row 748's stage 0 (PREDICTIONS-HARDENED-AJ-0,
8/8).

## Measured before the pin (scratch, and two measurement builds; not predictions)
- **T:** `python3 -I tools/llvm2s1.py object-CRC32/crc32_z.O0.ll --layer --no-default --cap-var` reprints TL_crc32_cv.lean byte
  for byte (the cv chain's flags, DESIGN §1); with `--poison-join`: ACCEPTED, 10 blocks, `arrays=[]`, 0 `FAULT`, `.load` 18 → 27,
  **9 statements** (block 4: 8, block 7: 1), no home or tmp path.
- **The dry derivation** (tools/mk_crc32_cvj.py, committed with this pin): token renames (`CVS`/`CVV` → `CVSJ`/`CVVJ`, `Cv` →
  `Cvj`, `cv` → `cvj`, the module), printed, none twice, no plain name left; `vrunCJ`/`vrunCVJ` for `vrunC`/`vrunCV` (11 + 11);
  `hbyte` on v6, v4body, v3, v0, u6, u4, u3, u0 and both claims; (R) `v4body` (block 4's trip out of `v3`); NEW S2B/StepJC
  (`vstepCJ`, `vstepCVJ`, and stage 3's `vstepRJ`). tools/open_census.py over the dry set: 0 findings (5,454 declarations).
- **bf-636** (audit, attempts/Crc32CvjHB.lean, the first dry set under `#count_heartbeats`): `saltbuild EXIT=1`, TWO errors, at
  the FIRST `rfl` of the jump after the stepper in BOTH trip lemmas (v4body :190:26, u4 :347:33): the stepper stopped at a
  statement. Cause, read from tools/poison_census.py's operands: crc32's `*buf++` reads round k at a LEFT-NESTED offset (`o`,
  `o + 1`, `(o + 1) + 1`, …), not adler's `o + k`, so the folded facts missed rounds 3–8 (the row 748 card's both-forms rule, in a
  form it had not met). The generator now gives each block-4 address in BOTH forms, nested as T writes it and folded (14 facts a
  trip: `o`, `o + 1`, then both forms for k = 2…7); block 7 reads at bare `o` (1 fact). 30 byte facts in all.
- **bf-637** (audit, attempts/Crc32CvjHB2.lean, the corrected dry set): `saltbuild EXIT=0`, 0 errors, 0 `sorry`; 23 declarations;
  **u4 210,738, v4body 203,270** (elaboration alone); every other ≤ 21,963. So arm (A) on both, `set_option maxHeartbeats 400000
  in` at the measured need (derived from hb_table.py's output by a script); the regenerated files differ from the measured dry
  files by exactly those 4 lines.

## The objects (this pin)
- **0a** `Brownfield/TL_crc32_cvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-CRC32/crc32_z.O0.ll --layer
  --no-default --cap-var --poison-join --lean <ABSOLUTE path> --name tl_crc32_cvj`; `Brownfield/S2B/StepJC.lean` (macros only).
- **0b** `Brownfield/GreenCrc32CvJ.lean`, **0c** `Brownfield/GreenCrc32CvJV.lean`, by `python3 -I tools/mk_crc32_cvj.py --budget
  400000 --reading '210,738 (bf-637)' u4 --budget 400000 --reading '203,270 (bf-637)' v4body . Brownfield`.

## Predictions
| id | prediction |
|---|---|
| HE1 | The committed TL file is the scratch print byte for byte (9 statements, 27 loads, 0 stores, 0 `FAULT`); StepJC declares nothing. |
| HE2 | ONE build (target `Brownfield.GreenCrc32CvJV`, which imports the others) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. |
| HE3 | `crc32_cvj_safe`'s statement = `crc32_cv_safe`'s under the renames with EXACTLY the `hbyte` binder added (token diff); it, `v3` and `v4body` within the three axioms; `vrunCJ` steps every statement (the plain's 0 `ite_cases`, 0 `letIteT`). |
| HE4 | `crc32_cvj_value` = `crc32_cv_value` plus exactly `hbyte` (the same check), and `u4` within the three axioms; `cvj_init_eq` by `rfl`. |
| HE5 | Exactly two `set_option maxHeartbeats` lines in the two proof files, each `400000`, on v4body and u4; no heartbeat error. |
| HE6 | **The red** (attempts/GreenCrc32CvJMutB.lean, audit): v4body's two facts at round 5's address (`hb4n`, `hb4`: both its forms) deleted: **exactly ONE error, in v4body, at :110:26** (the FIRST `rfl` of the jump after `vrunCJ`, bf-625's rule; line 112 of the green less the two deleted lines). |
| HE7 | Budget ≤ 5 logs at P2, the two measurements included (bf-636, bf-637, the green, the red, one spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a statement the steppers cannot close with the facts in context; a heartbeat error under the two budgets or at the default; an
axiom beyond the three; a statement differing from the plain beyond the renames and `hbyte`; this file edited after the objects
exist, except an addendum.

## ADDENDUM 1 — the first build (2026-12-05, after bf-638, before the red is built)
- **bf-638** (`saltbuild EXIT=0`, P2): 0 errors in both orders, 0 `sorry`, 0 warnings naming a new file; StepJC 1.1 s, TL_crc32_cvj
  1.6 s, GreenCrc32CvJ 18 s, GreenCrc32CvJV 19 s; `eCvj'_eq` on [propext]; `v3`, `v4body`, `crc32_cvj_safe`, `u4`,
  `crc32_cvj_value` on [propext, Classical.choice, Quot.sound]. GREEN at the first build; the objects are the dry run (`cmp`,
  three files) and the TL file the scratch print.
- The red attempts/GreenCrc32CvJMutB.lean: the green with lines 103–104 (`hb4n`, `hb4`) deleted by `awk`; `diff`: those two lines
  only; line 110 of the red is the jump refine. HE6's site stands (:110:26). No prediction moves.
