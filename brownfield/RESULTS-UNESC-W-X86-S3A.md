# RESULTS-UNESC-W-X86-S3A — STATUS-vir row 826, stage S3a: the generic stage-3 rule for T's `--in-tag` dispatch

Scored 2026-12-06 by the 198th vir head against PREDICTIONS-UNESC-W-X86-S3A (pin fe749e0c). Three logs: bf-906 (THE ARM, built
first), bf-907, bf-908. **7 of 7 HOLD**, S3A-4 with its goal's printed form noted. **Every result names the helm's condition
(@130,049,419): under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86
too, so the program is not byte-for-byte sudo's caller.** The rule itself names no program and no tag.

## Scores
| id | verdict | the reading |
|---|---|---|
| S3A-1 | **HOLDS** | A fresh regeneration by tools/mk_s3a_disp_reds.py into scratch after the three builds: `cmp` 0 for both red files and the printout. |
| S3A-2 | **HOLDS** | THE ARM, built before SrcDisp.lean was ever built: bf-906 `attempts/S3aDispArm.lean`, `saltbuild EXIT=1`, exactly 2 errors (`:L:C: error` 2, `^error:` 0), **20:29** and **30:29**, each "unsolved goals" with the goal still `SrcInRange (Tm.letE tunit (…the whole dispatch…), σ)`: HEAD's stepper (SrcGc's `vrunRSNJG`) takes no step into a dispatch. |
| S3A-3 | **HOLDS** | bf-907 `Brownfield.S2B.SrcDisp`: `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; built in 4.1 s. 5 axiom lines, each `[propext, Classical.choice, Quot.sound]` (`opStep_load_int`, `ldArm_ret`, `steps₂_ite_ret`, `disp_head_ret`, `srcR_disp`). Both witnesses, E1 (constant tag) and E2 (FREE tag), close under `vrunRSNJGD` inside the EXIT=0. |
| S3A-4 | **HOLDS** (the goal's printed form noted) | Built after bf-907 read EXIT=0. bf-908 `attempts/S3aDispRed.lean`: `saltbuild EXIT=1`, exactly 1 error (`:L:C: error` 1, `^error:` 0), **20:77**, "unsolved goals", case `refine_4` (srcR_disp's `hrest`), at a free cell `x✝ : ℤ`. The goal prints UN-normalised, `Tm.subst 0 (Atom.const (Const.int x✝)) (Tm.ret (Atom.prim L1.Prim.add [Atom.var 0, Atom.const (Const.int 9223372036854775807)]))`, where the row wrote the normalised `ret (prim add [const (int n), …])`: the stepper's `try vnorm` runs only after a step that succeeds, and no step succeeds on that goal. The same object, the site and the count as pinned. |
| S3A-5 | **HOLDS** | Re-run at the score from the committed tool: selftest 6 of 6; W 20 = sel 0, pj 9, gc 0, disp 11, NONE 0; the c-ares whole 34 = sel 4, pj 18, gc 12, disp 0, NONE 0. |
| S3A-6 | **HOLDS** | 3 logs (bf-906, bf-907, bf-908), inside the 2–4 estimate; no probe. |
| S3A-7 | **HOLDS** | `git diff --name-only --diff-filter=MDR fe749e0c^..HEAD` lists 0 files (measured before this file's commit; re-measured after it in the commit's record). |

## What is now proved (Lean, generic: names no program)
- **`srcR_disp`:** a let-bound dispatch `letE (ite c₁ L₁ (ite c₂ L₂ L₃)) rest`, each Lᵢ a load arm `letE (ret kᵢ) (letOp load
  [var 0, iᵢ] (ret (var 0)))`, is in range when its two tests and three arms are and the rest is in range at EVERY integer. The
  tests are split by `srcR_iteB`, never decided, so a tag that is a loaded cell needs no fact; the rest is proved ONCE (not per
  arm), so eleven dispatches in a row cost eleven rests, not 3¹¹.
- **`disp_head_ret`** (from `ldArm_ret`, `steps₂_ite_ret`, `opStep_load_int`): the dispatch's head returns an integer constant
  on the store it started with; a faulting arm (the load at −1) never returns, so the claim is vacuous there.
- **The stepper `vrunRSNJGD`:** the dispatch first, then SrcGc's `vstepRSNJG` (select, poison join, gep-chain join and every
  in-block rule). On W's term the four patterns cover all 20 let-bound `ite`s (11 dispatches, 9 poison joins, 0 unmatched).

## What R1 shows
The rule claims nothing about the loaded value: a rest that is in range only for small cells (`cell + (2^63 − 1)`) is left
open at a free cell. Stage 3 over W's blocks must therefore keep each dispatched cell's use in range from the term itself or
from a fact it carries. What was read (not built): the first site's rest opens with a poison join testing `0 ≤ v ∧ v ≤ 255` on
the cell; whether stage 3 needs that range as a carried fact is row 827's to measure.

## Limits
- Syntax-level coverage only: `letite_census.py` matches patterns on T's untyped Code; whether each site's side conditions hold
  (its tests and arms in range, the arm's index `0 + o` in range at the state's offset) is stage 3's (row 827).
- The witnesses use constant offsets (`0 + 3`); W's arms index at the state's offset, a free `0 + o` at stage 3, which this
  stage did not exercise.
- The stepper family for W's blocks (this RSN-based one, or a deciding RS/RSB twin: a seat card) is row 827's
  choice, after tools/weighted_planner.py prices the blocks.

## Disclosed
- Before the pin, this stage's predictions file was first written over row 823's own PREDICTIONS-UNESC-W-S3A.md in the working
  tree; restored by `git checkout` before any commit (git status clean on it) and this stage's records renamed
  `…-UNESC-W-X86-S3A`. No commit ever carried the overwrite.
