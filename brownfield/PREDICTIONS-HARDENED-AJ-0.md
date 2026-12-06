# PREDICTIONS — STATUS-vir row 748, adler32_z's stage 0: the HARDENED term, its SAFETY triple and its VALUE

Pinned 2026-12-05 by the 179th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any build of them. DESIGN-ADLER-HARDENED (§3–5, ADDENDA 1–3) prices the row (10–21 logs; stage 0: 3–6). Template: row 746's
stage 0 (PREDICTIONS-HARDENED-LJ-0, 8/8). The red's site is fixed in a dated addendum after the objects exist and before the red
is built.

## Measured before the pin (scratch, and one measurement build; not predictions)
- **T control.** At the recorded command (`--layer --no-default --cap-var`, PREDICTIONS-ADLER-CV0), T reprints
  Brownfield/TL_adler_cv.lean byte for byte (`cmp` rc 0).
- **The hardened print** (`--poison-join` added; the cv chain's own flags, DESIGN §1): T ACCEPTED, 31 blocks, `arrays=[]`,
  0 `FAULT`; counted in each file `.load` 35 → 70, `.letE` 35 → 105, `.letOp` 210 → 245, `.store` 0 → 0. The print names no
  home or tmp path. tools/poison_census.py: **35 statements**, in blocks 1 (1), 11 (1), 18 (16), 24 (16), 27 (1), each a test
  `0 ≤ v ∧ v ≤ 255` on the loaded value; the DO16 loads at `o + 0` … `o + 15`. As DESIGN §1–2 measured.
- **The dry derivation** (tools/mk_adler_cvj.py into scratch, committed with this pin): every rename prints the tokens it touches
  and no plain name survives (asserted); every edit anchor at its stated count; `vrun` → `vrunJ` 38 (safety), `vrunV` → `vrunVJ`
  7 + 11 + 7 + 17 (V1–V4); **80 byte facts**: 2 for each single read (b1, b10, b26; v1; w10; y26) and 17 for each DO16 trip
  (b18body, b24body; x18body; y24body). The new tokens (`Brownfield.AVJ`, `FatAvj`, `TAvj`, `eAvj`, `DlAvj`, `goAvj`, `goRAvj`,
  `jAvj`, `avj_chain`, `avj_default`, `adler_cvj_`, `wf_avj`, `fn_avj`, `ok2_avj`, `tl_adler_cvj`, `TL_adler_cvj`,
  `AdlerCvjProbe`, `GreenAdlerCvJ`, `StepJB`, `vstepJ`, `vrunJ`, `b24body`) each occur 0 times in the tree (`git grep -F`, .lean
  and .py; control `FatAv` 499).
- **tools/open_census.py over the eight dry files: 0 findings** (5,318 declarations indexed). Its first run left
  `Brownfield.S2B.StepJB` unresolved (`--dry` resolves an import by its last component, and the dry file sat in a subdirectory);
  re-run with every dry file in one flat directory, each import closure 93–102 files, only Mathlib external: 0 findings.
- **bf-623 (audit, attempts/AdlerCvjHB.lean by tools/hb_dry_concat.py --skip-kernel: the DRY TL file, StepJB, the probe's
  `def`s and the five proof files concatenated, every theorem under `#count_heartbeats in`, `Elab.async false`, elaboration
  alone):** `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 57 declarations. **The four DO16 trip declarations read
  264,759 (b18body), 269,080 (b24body), 269,754 (x18body) and 274,150 (y24body)**, against the plain chain's 152,999 / —
  / 156,500 / 159,393 in the same mode (bf-289; the plain b23 held block 24's trip inline at 162,907, the hardened b23 reads
  6,512); every other declaration ≤ 33,228 (eAvj'_eq). So DESIGN §4's (R) is taken (block 24's trip is its own lemma `b24body`)
  and arm (A) on each of the four: `set_option maxHeartbeats 400000 in` at its measured need (row 745's arm, under the arm's
  400,000 ceiling, so no cut (B)). The four comments' figures were checked against hb_table.py's output by a script (4 EQUAL).
- **A design amendment:** `vrunRSAJ` is NOT a stage-0 object. `vstepRSA` is a local macro of S2B/SrcAv.lean (line 55), so its
  hardened twin belongs to stage 3's generated file; StepJB (new) holds `vstepJ`/`vrunJ` only.

## The objects (this pin)
- **0a** `Brownfield/TL_adler_cvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-ADLER/adler32_z.O0.ll --layer
  --no-default --cap-var --poison-join --lean <ABSOLUTE path> --name tl_adler_cvj`; `Brownfield/S2B/StepJB.lean` (macros only:
  `vstepJ` = `vstep`, then StepJ's `letIteT_rule` with its test closed by `simp … <;> vomega`; `vrunJ` over it) and
  `Brownfield/AdlerCvjProbe.lean` by tools/mk_adler_cvj.py.
- **0b** `Brownfield/GreenAdlerCvJ.lean` by the same tool: GreenAdlerCv under asserted renames (`Brownfield.AV` → `Brownfield.AVJ`,
  `Av` → `Avj`, `_av`/`av_` → `_avj`/`avj_`, `tl_adler_cv` → `tl_adler_cvj`, the modules, `adler_cv_` → `adler_cvj_`), `vrunJ`
  for `vrun` (38), `import Brownfield.S2B.StepJB`, `hbyte` (∀ i, 0 ≤ i → i < L → f (b + i) a byte) as the first explicit binder of
  b1, b10, b18body, b24body, b18, b16, b23, b21, b26, b0 and on the claim (passed at every call), the byte facts (40), **b24body
  NEW** (block 24's trip out of b23, b18body's proof shape, y24body's continuation form), the budgets on b18body and b24body.
- **0c** `Brownfield/GreenAdlerCvJV1.lean` and `GreenAdlerCvJV2.lean`: V1/V2 the same way with `vrunVJ` for `vrunV`; `hbyte` on
  v1, v0 and adler_cvj_value1; w10, w0 and adler_cvj_value_short; 2 facts each (v1, w10).
- **0d** `Brownfield/GreenAdlerCvJV3.lean` and `GreenAdlerCvJV4.lean`: `hbyte` on x18body, x18, x16; y26, y24body, y23, y21, x0,
  adler_cvj_value_long and adler_cvj_value (each call passes it); facts 17 (x18body) and 19 (y24body, y26); the budgets on
  x18body and y24body.

## Predictions
| id | prediction |
|---|---|
| HA1 | The committed TL file is the scratch print byte for byte (so: 35 statements, 70 loads, 0 stores, 0 `FAULT`). StepJB declares nothing. |
| HA2 | AdlerCvjProbe GREEN at its first build: `wf_avj` (`wfB 1`), `fn_avj`, `ok2_avj` and the control `wf_avj_short` (`wfB 0` false), each by `decide +kernel`, within the three axioms. |
| HA3 | GreenAdlerCvJ GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `adler_cvj_safe`'s statement differs from `adler_cv_safe`'s by exactly the name, the `hbyte` binder and the term (`eAv'` → `eAvj'`); it and `b24body` within the three axioms; `vrunJ` (and `vrunVJ` in V1–V4) steps every statement it meets: no hand step, so each of the five proof files has the plain's `ite_cases` count (0, 2, 1, 0, 0) and 0 `letIteT`. |
| HA4 | GreenAdlerCvJV1 and V2 GREEN at the same build: `adler_cvj_value1` and `adler_cvj_value_short` = the plain claims' statements plus `hbyte` (the same check), within the three axioms. |
| HA5 | GreenAdlerCvJV3 and V4 GREEN at the same build: `adler_cvj_value_long` and the WHOLE claim `adler_cvj_value` = the plain claims plus `hbyte`, within the three axioms. ONE build (`Brownfield.GreenAdlerCvJV4`, which imports the other six) is the first build of all seven files. |
| HA6 | Exactly four `set_option maxHeartbeats` lines in the seven files, each `400000` and each on one of b18body, b24body, x18body, y24body; no heartbeat error at the first build, and every other declaration at the default. |
| HA7 | **The red** (attempts/GreenAdlerCvJMutB.lean, audit): the green GreenAdlerCvJ with b24body's fact `hb7` (at `b + (o + 7)`) deleted: **exactly ONE error, in b24body**, on the line of the `refine jAvj (H23 …)` that follows its `vrunJ` (`vrunJ` stops at the eighth statement, whose test it cannot close, and the jump's refine meets that statement); the site in the addendum. |
| HA8 | Budget ≤ 4 logs at P2 for this pin, bf-623 included (the measurement, the green, the red, one spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a statement the stepper cannot close with the facts in context (then a fact is missing or in the wrong form); a hand step needed
for a poison statement; a heartbeat error under the four budgets, or anywhere at the default; an axiom beyond the three; this file
edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05, after bf-624, before the red is built)
- **bf-624** (`saltbuild EXIT=0`, P2, target `Brownfield.GreenAdlerCvJV4`): 0 errors in both orders, 0 `sorry`; all eight new
  modules built (StepJB 0.97 s, TL_adler_cvj 3.6 s, AdlerCvjProbe 1.5 s, GreenAdlerCvJ 36 s, CvJV1 1.6 s, CvJV2 2.1 s, CvJV3 23 s,
  CvJV4 23 s); 0 of the log's 155 warnings names a new file (all are pre-existing modules' lints). The probe's four checks and
  `eAvj'_eq` on [propext]; `b16`, `b24body`, `adler_cvj_safe`, `v3`, `adler_cvj_value1`, `w10`, `adler_cvj_value_short`, `x16`,
  `y23`, `adler_cvj_value` on [propext, Classical.choice, Quot.sound]; `inv_step` on [propext, Quot.sound]. GREEN at the first
  build. The objects are byte-equal to the dry run (`cmp`, seven files) and the TL file to the scratch print (HA1).
- **The red** attempts/GreenAdlerCvJMutB.lean: the green GreenAdlerCvJ with line 180 (b24body's `have hb7 …`, the fact at
  `b + (o + 7)`) deleted by `awk`; `diff`: that line only (b18body's `hb7`, line 245 of the green, untouched). **HA7's site: line
  189 of the red file**, `  refine jAvj (H23 _ _ _ ?_) rfl rfl`, the tactic after b24body's `vrunJ`. Its COLUMN is not pinned:
  every earlier red of this kind met an `ite_cases` after the stopped stepper (its second `rfl`), and none has met a jump's
  `refine`; the candidates by codepoint are 9 (`jAvj`, the application's type mismatch), 29 and 33 (the two `rfl`). Pinned: ONE
  error, in b24body, on line 189; the red file's `#print axioms` lines then read `eAvj'_eq` [propext] and `b16`, `b24body`,
  `adler_cvj_safe` with `sorryAx` beside the three. No prediction moves.
