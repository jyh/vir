# PREDICTIONS — STATUS-vir row 600, stage 0b: m2's green triple ported onto its `--cap-var` term (D6's stage 0b shape)

Pinned 2026-12-02 by the 135th vir head on local branch `brownfield-layer`, BEFORE GreenUnescM2Cv.lean is written and before any
build of it. Stage 0a is scored (RESULTS-M2-CV0, b96f9c8). Arm (S): safety only, so the port carries one file, GreenUnesc2.

## The object
- **tools/mk_unesc_m2_cv.py**, a wrapper of tools/cv_port.py in D6's shape (renames, keep = the block lemmas w9 w8 w7 w1 w0, the
  closed instance `eMv' ua size fr := ((eMv size).subst 0 (.const (.cap fr))).subst 0 (.const (.cap ua))`).
- **NEW, an engine key `default` (tools/cv_port.py) and tools/default_block_cv.py.** m2's dispatcher DEFAULT (block 9) holds two
  stores and a load. Under `--cap-var` each takes its cap through a `letE`, so the source's literal `mRet` (GreenUnesc2.lean:25) is
  not the cap-var term's default, and `(splitN 64 tl_unesc_m2_mcv_body).2 = mRet` would be false. D6's and strlcpy's defaults hold
  no memory op, which is why their ports never met this. The key carries `mRet` by force and replaces it with
  `def mvRet : Code := <the cap-var default, printed by default_block_cv.py>`, and `mRet → mvRet` renames its two uses.
- **attempts/GreenUnescM2CvMutD.lean**, the red, written by a replace script from the generated file: mvRet's right-hand side
  replaced by GreenUnesc2's `mRet` text (the engine without the new key, in effect).

**Measured before this pin (no Lean):**
- default_block_cv.py --selftest: 0 of 2 failed. It reproduces GreenUnesc2's `mRet` and GreenUnescD6's `dRet` byte for byte from
  their TL files. A mutant that follows the THEN branch fails 2 of 2.
- The engine edit is guarded by the key: mk_adler_cv.py, mk_strlcpy_cv.py and mk_unesc_d6_cv.py `--check` read IDENTICAL, 12 of 12
  committed outputs.
- `mk_unesc_m2_cv.py --dry-run`: carried 19, dropped 1, opened 1 (`sM`), 3 prints, 159 lines; every rename fires.
- The cap-var default is 2,481 B, against mRet's 2,264 B.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| MC1 | `mv_chain` and `mv_default` (against the NEW `mvRet`) close by `rfl` in the first build. | the build log: no error at either |
| MC2 | `Brownfield.MV.unesc_m2_cv_safe` is GREEN within ≤ 3 builds (`saltbuild EXIT=0`, 0 errors in both orders, no `sorry`), on `[propext, Classical.choice, Quot.sound]`, with `unesc_m2_safe`'s statement word for word (`eUnescM2 ua size fr` read as `eMv' ua size fr`). `eMv'_eq` is on `[propext]`. The block lemmas carry their source tactic text unchanged. | the log's EXIT line and axioms lines; `diff` of the statement |
| MC3 | **The red** (one line changed: mvRet's right-hand side is the movechk default): `saltbuild EXIT=1` with **exactly ONE error, at `mv_default`'s `rfl`**. The block walks still elaborate, because both defaults are programs the walk can step. | the audit log, errors counted in both orders, and their lines |
| MC4 | **Budget:** GreenUnescM2Cv ≤ 170 lines; ≤ 3 builds to green plus 1 red; the only existing file edited is tools/cv_port.py (the named key, its control 12 of 12 IDENTICAL above). | `wc -l`; `git diff --name-status --diff-filter=MDR` |

## What would show this wrong
- mv_default false with the NEW mvRet (the tool printed a block splitN does not reach); a block lemma needing new tactic text under
  the letE caps (D6's did not); MC3's red erroring at a second site, or at none (then the key fixed nothing the red can see);
  any axiom beyond the three; this file edited after GreenUnescM2Cv.lean exists.
