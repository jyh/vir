# RESULTS-UNESC-W-S3A — STATUS-vir row 823 S3a: the W twin's tag-independent outer-loop block lemmas — US3A-2 and US3A-4 FALSE as pinned; US3A-1, US3A-2′, US3A-3 HOLD

Scored 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-S3A as pinned at 75b3a8c7
and its ADDENDUM 1 at 5e66b5e0 (written after bf-893, before bf-894). **The helm's condition (@130,049,419), stated with the
result: under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so
the program is not byte-for-byte sudo's caller.**

## The result
W's blocks 28 (the return, NULL and not), 21 and 24 (`return NULL`), 27 (`*--to = '\0'`, then the return) and the NULL lemma
hold at any tag of from, by D6's GreenUnescD6CvJV2 tactic text under S2a's map plus ONE replacement the pin did not foresee:
`convert h2 using 1` → `using 2` at w27V's two arms (W's four regions put call's contents one `∗` deeper than D6's user_args).

## Scoring
| id | verdict | evidence |
|---|---|---|
| US3A-1 | HOLD | A fresh regeneration by the ADDENDUM's generator at scoring `cmp`s 0 for both files. (The pin's generator's output differed from it at exactly lines 79 and 85, ADDENDUM 1.) |
| US3A-2 | **FALSE** | bf-893: `saltbuild EXIT=1`, 2 errors (A 0, B 2) at 79:38 and 85:38, `` `simp` made no progress ``, both in w27V; the other five lemmas green. The cause is in ADDENDUM 1: an equation of assertions at depth 1, read from the text. |
| US3A-2′ | HOLD | bf-894 (after ADDENDUM 1): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all 6 axiom lines `[propext, Classical.choice, Quot.sound]`. |
| US3A-3 | HOLD | bf-895 (the red, the file byte-identical to the pin's): `saltbuild EXIT=1`, exactly 1 error (A 0, B 1) at 22:35, `Application type mismatch` (w28T_vF: the clear flag's return claimed NULL); 0 `Stack overflow`. |
| US3A-4 | **FALSE** | 3 logs (bf-893, bf-894, bf-895), not 2. The no-edit half holds: `git diff --name-only --diff-filter=MDR 75b3a8c7^..HEAD` lists 0 files (the addendum modified only files this pin added). bf-893's and bf-895's home paths rewritten to the committed form before the add. |

## The miss, and what would have caught it
The pin's "What would show it wrong" named block 27's map and its probe, not the post's SHAPE. The port changed the
precondition's region count (2 → 4) and the pin did not ask what that does to any tactic that destructures the precondition
(`obtain ⟨σ1, σ2, …⟩ := h`) or converts at a fixed depth. **For S3b (the outer loop) and S4: a grep of the source for
`obtain ⟨σ1, σ2` and `convert … using` before the pin; each such site is a predicted change, not a surprise.**
