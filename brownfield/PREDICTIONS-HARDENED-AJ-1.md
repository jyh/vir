# PREDICTIONS — STATUS-vir row 748, adler32_z's stages 1+2 and 3: the HARDENED typed term, its statics, env, transfer, and in range

Pinned 2026-12-05 by the 179th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any build of them. DESIGN-ADLER-HARDENED §5 prices stages 1–3 at 3–8 logs (+1–3 for the cut tool, ADDENDA 2–3, already done).
Stage 0 is RESULTS-HARDENED-AJ-0 (8/8). Template: row 746's stages 1–3 (PREDICTIONS-HARDENED-LJ-1). The reds' sites are fixed
in a dated addendum after the objects exist and before the reds are built.

## Measured before the pin (scratch, and one measurement build; not predictions)
- **The dry derivation** (tools/mk_adler_cvj_s123.py into scratch, committed with this pin): token renames (the stage-0 family
  plus `Γa`, `eTyA`, `lift_tyA`, `ctlA_`, `ownA_`, `SRCA`, and SrcAv's local macros), every touched token printed, none renamed
  twice, no plain name left; its self-check (names mapped back) leaves 1 changed line in TypedAvj, StaticsAvj and SrcTypedAvj
  (the provenance line), and in EnvAvj, TransferAvj and SrcAvj exactly the hand edits below.
- **EnvAvj imports EnvAv's generic `envRel_cap1`** instead of redeclaring it (EnvKj's precedent, row 735).
- **SrcAvj comes from tools/SrcAv.lean.template**, SrcAv's own source: the six DO16 cuts are re-derived (a round is 6 spine
  bindings plain and 7 hardened: 18 at 24/48/72 → 28/56/84, 24 at 25/49/73 → 29/57/85, = DESIGN ADDENDUM 3), each tail spliced
  whole from tools/split_block_cv.py on TL_adler_cvj, its LIVE line checked against the plain's relative to the cut (the two
  newest bindings, [binding 0,] the state, the fix atom); `vrunRSNJ` for `vrunRSN` (32); each DO16 part's hand `iterate 22
  (vstepRSN; …)` becomes `iterate 38 (vstepRSNJ; …)` (6): a plain round is 6 in-range steps, a poison statement adds 4
  (`srcR_pj`, then its else arm's `letE`, its load at −1, its `ret`), and a part walks 4 rounds less the 2 adds `srcR_mopA`
  erases (4·6 − 2 = 22, asserted; 4·10 − 2 = 38).
- **A finding against DESIGN §3:** SrcAv's `vstepRSA`/`vrunRSA` are DEFINED in SrcAv and used 0 times (the design's "2 + 2"
  counted the definition lines). No `vrunRSAJ` is needed; the local macro is kept, renamed, over `vstepRSNJ`.
- **tools/open_census.py over the six dry files: 0 findings** (5,401 declarations indexed; every import resolved, closures
  75–114 files, only Mathlib external).
- **bf-626 (audit, attempts/AdlerS123jHB.lean by tools/hb_dry_concat.py --skip-kernel: the six DRY files concatenated, every
  theorem under `#count_heartbeats in`, elaboration alone):** `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 69
  declarations. So `iterate 38` is accepted at every part (a wrong count fails at the part's bridge). **The eight DO16 parts read
  302,974 (z24), 295,342 (z18), 275,912 (z24p1), 272,085 (z18p1), 241,987 (z24p2), 238,900 (z18p2), 227,273 (z24p3) and 226,995
  (z18p3)**, against the plain's 75,851–110,140 in the same mode (bf-304); every other declaration ≤ 150,302 (`avj_frag_typed`).
  So arm (A) on each of the eight, `set_option maxHeartbeats 400000 in` at its measured need, under the arm's 400,000 ceiling (no
  cut (B)); the budget arguments were derived from hb_table.py's output by a script, not typed, and the regenerated files differ
  from the measured dry files by exactly those 16 lines.
- (Before this pin, its own commit: tools/hb_dry_concat.py's import check became an order check; AJ-0's measurement file
  regenerates byte-identical.)

## The objects (this pin)
`Brownfield/S2B/TypedAvj.lean`, `StaticsAvj.lean`, `EnvAvj.lean`, `TransferAvj.lean`, `SrcAvj.lean`, `SrcTypedAvj.lean`, by
`python3 -I tools/mk_adler_cvj_s123.py` with the eight `--budget 400000 --reading R DECL` arguments above, into Brownfield/S2B.

## Predictions
| id | prediction |
|---|---|
| HB1 | The six committed files are the dry run byte for byte (`cmp`). |
| HB2 | ONE build (targets `Brownfield.S2B.SrcTypedAvj Brownfield.S2B.EnvAvj`, which import the other four) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; every declaration of the six within the three axioms. |
| HB3 | Stage 1 as for the plain term: `avj_typedB`, `avj_wfB`, `avj_fnOk`, `lift_tyAj` (by `rfl`); the controls `ctlAj_untyped`, `ctlAj_pair` (false), `ctlAj_nostore`, `ownAj_untracked` (true). |
| HB4 | Stage 2: `avj_ok2`, `ctlAj_ok2_big` (false), `avj_hT`, `avj_link`, `avj_compile_noovf` (with EnvAv's `envRel_cap1`), `avj_lowerT_link`, `avj_frag_typed`, `avj_frag_eAvj'`; `avj_value_typed` = `av_value_typed`'s statement with exactly the `hbyte` binder added (token diff, the plain renamed). |
| HB5 | Stage 3: `adler_cvj_srcInRange` and `avj_srcInRange_typed` = the plain statements under the renames only (in range needs no byte fact: `srcR_pj` walks both arms); SrcAvj holds exactly eight `set_option maxHeartbeats 400000`, on z18, z18p1–p3, z24, z24p1–p3, and no error under them or at the default elsewhere. |
| HB6 | **Red A** (attempts/TransferAvjMutB.lean, audit): `hbyte` dropped from `avj_value_typed`'s application of `adler_cvj_value`: **ONE error**, at that application; the site in the addendum. |
| HB7 | **Red B** (attempts/SrcAvjMutI.lean, audit): z18p1's `iterate 38` lowered to `iterate 37`: **ONE error, in z18p1** (one step short, the part's `srcR_mopA` erasures land one binding early and its bridge to z18p2 no longer meets the goal); the site in the addendum. |
| HB8 | Budget ≤ 5 logs at P2 for this pin, bf-626 included (the measurement, the green, two reds, one spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a poison statement `vrunRSNJ` or the hand `iterate` cannot step; a part whose bridge fails; a heartbeat error under the eight
budgets or at the default elsewhere; an axiom beyond the three; a statement that differs from the plain beyond the renames (and
`hbyte` in the value theorem); this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the reds' sites (2026-12-05, after bf-627, before the reds are built)
- **bf-627** (`saltbuild EXIT=0`, P2, targets `Brownfield.S2B.SrcTypedAvj Brownfield.S2B.EnvAvj`): 0 errors in both orders,
  0 `sorry`; the six modules built (TypedAvj 6.6 s, StaticsAvj 8.6 s, EnvAvj 1.1 s, TransferAvj 10 s, SrcAvj 99 s, SrcTypedAvj
  0.9 s); the 27 warnings naming them are the plain files' own 27 lints (bf-296: 26 in SrcAv, 1 in StaticsAv, the same kinds and
  counts). Every `#print axioms` line of the six within the three (the typed, statics and link facts on [propext];
  `avj_compile_noovf`, `avj_value_typed`, SRCAJ's printed lemmas, `adler_cvj_srcInRange`, `avj_srcInRange_typed` on [propext,
  Classical.choice, Quot.sound]). GREEN at the first build. The objects are byte-equal to the dry run (`cmp`, six files).
- **Red A** attempts/TransferAvjMutB.lean: the green TransferAvj with `hbyte` dropped from line 44's application of
  `adler_cvj_value` (`sed` on that line; `diff`: line 44 only). **HB6's site: :44:55**, the argument `len` that now takes
  `hbyte`'s slot (row 746's red A rule, `:43:93`, the argument after the dropped one).
- **Red B** attempts/SrcAvjMutI.lean: the green SrcAvj with z18p1's `iterate 38` lowered to `iterate 37` (line 312; `diff`: that
  line only). **HB7's site: line 318**, z18p1's bridge `exact h` (the two `srcR_mopA` refines erase round 8's zext and first add,
  one binding early, so the goal still holds the second add where `h` begins at the cut); column 8 (`h`) or 2 (`exact`), not
  pinned. Named alternative: if `srcR_mopA` refuses the zext, the error is at line 313 instead; either way ONE error, in z18p1;
  z18p1 and every lemma above it in the chain (z18, z18L, …, `adler_cvj_srcInRange`) then read `sorryAx`. No prediction moves.
