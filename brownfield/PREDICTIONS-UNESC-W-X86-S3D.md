# PREDICTIONS-UNESC-W-X86-S3D — STATUS-vir row 827, stage S3d: the W twin at stage 3 from its top, and hsrc discharged (pinned before the builds)

Written 2026-12-06 by the 201st vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-918 and bf-919.** The objects are
committed with this file. The stage is PLAN-UNESC-W-X86-S3 §4's S3d (estimate 1–2 logs), after S3b (RESULTS-UNESC-W-X86-S3B,
e7d46c93), SrcWj5's form (the c-ares whole's S3d). **Every result names the helm's condition (@130,049,419): under `--in-tag` the
caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not
byte-for-byte sudo's caller.**

## 1. Read before the pin (no Lean)
- `eWv'_eq` (GreenUnescWJV3, S12's splice): the closed instance IS `.app FatWv` of block 0's state, every slot a constant (tag
  0, size and d7 `BitVec.ofNat Width.w64.n 0`, av, to, from, retval 0, the four caps, flag false, from's tag 0, the trailing 0).
  So the top is ONE jump into S3b's `uw_srcR` (no entry letOps, unlike the c-ares whole's five `ofInt`s), its state unified by
  `rfl`.
- S12 already proved the transfer's three inputs (TransferUw: `uw_frag_eWv'`, `uw_frag_typed`, `uw_lowerT_link`) and left
  `uw_compile_noovf`'s `hsrc` open (EnvUw), in Γ₀'s order [s2, s1, call, NewArgv].

## 2. The objects
- `tools/mk_unesc_w_s3d.py` (new): writes the file from a hand-written template; `uw_compile`'s statement is SPLICED from
  EnvUw.lean's `uw_compile_noovf` (the `(hsrc : …)` binder line replaced by the four length bounds; refused unless each anchor
  occurs once). `--red` writes the top theorem alone with its jump state named `0 0 0 0 0 0 false 1` (from's tag 1; T's is 0).
- `Brownfield/S2B/SrcUwT.lean` (GENERATED): `SRCUW.uw_srcInRange` (eWv' in range on every store whose four regions have lengths
  ≤ 2^60), `S2BS.uw_srcInRange_typed` (by `ST.srcInRange_transfer`), `S2BE.uw_compile` (`uw_compile_noovf` with `hsrc`
  discharged; hypotheses: σ well-formed, placed, cells in range, the four lookups, the four lengths ≤ 2^60).
- `attempts/SrcUwTRed.lean` (GENERATED, `--red`).

## 3. Predictions
| id | prediction |
|---|---|
| S3D-1 | A fresh regeneration into scratch at the score is byte-equal (`cmp` 0) for both files. |
| S3D-2 | **The red first**: bf-918 `attempts/SrcUwTRed.lean`: `saltbuild EXIT=1`, exactly **1** error in both orders, at **25:119** (the jump's SECOND `rfl`, the state `sWv 0 … 1` against T's tag 0: "Application type mismatch"; the site by the rule bf-915's 155:65 measured, the second `rfl`'s 0-based column). |
| S3D-3 | bf-919 `Brownfield.S2B.SrcUwT`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **3** axiom lines (`uw_srcInRange`, `uw_srcInRange_typed`, `uw_compile`), each a subset of `[propext, Classical.choice, Quot.sound]`. |
| S3D-4 | 2 logs (bf-918, bf-919), inside the 1–2 estimate. |
| S3D-5 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |

## What would show it wrong
- The jump's `rfl` failing in the GREEN (eWv'_eq's `BitVec.ofNat Width.w64.n 0` not meeting `uw_srcR`'s `_` by unification):
  then the state is named explicitly.
- An import clash between S3b's stack (SrcDispR, GreenUnescWJ) and S12's (EnvWj, TransferUw), never imported together before:
  an error at an import or a duplicate declaration.

## What it completes
With S3D-3, row 827 is DONE: the W twin's compile theorem holds with no open premise beyond the store's own facts and the four
lengths. Next is row 828 (X1/X2 at x86).
