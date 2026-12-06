# RESULTS-UNESC-W-S1 — STATUS-vir row 823 S1 (the skeleton half): sudo 1.9.5p2's W twin's value skeleton and the tag-dispatch stepper — 7 of 7 HOLD

Scored 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-S1 as pinned at
fba54595 (before either build). **The helm's condition (@130,049,419), stated with the result: under `--in-tag` the caller's
pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte
sudo's caller.** The heap region `call` rests on heapcap's TRUSTED allocator contract.

## The result
The fixed W twin's VALUE skeleton elaborates over T's hardened term with four regions `NewArgv ∗ (call ∗ (s1 ∗ s2))`, and the
stepper now goes THROUGH T's `--in-tag` dispatch: `v19a` (from's tag 1) reads s1 on region 3 and `v19b` (tag 2) reads s2 on
region 4, each by `vrunVW4` with no hand step. Every one of StepW4's five stepping rules is on that path (each mutant red),
and the stepper before StepW4 stops at the dispatch (both controls red).

## Scoring
| id | verdict | evidence |
|---|---|---|
| US1-1 | HOLD | A fresh `python3 -I tools/mk_unesc_w_s1.py DIR` into an empty directory at scoring: both files `cmp` 0 against `Brownfield/`, as at the pin. |
| US1-2 | HOLD | bf-887 (`Brownfield.GreenUnescWJ`, src 5a9479d9eadd5a10): `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`. The 13 `#print axioms` lines: `wv_chain` `[propext]`; the other twelve (StepW4's seven rules and the five smoke lemmas) `[propext, Classical.choice, Quot.sound]`; no `sorryAx`. StepW4 built in 4.5 s, the skeleton in 1.7 s (the log's lines). |
| US1-3 | HOLD | `wv_chain`, the length example, `wv_default`, `FatWv_subst` elaborated by `rfl` with no `set_option` (inside bf-887's 1.7 s). |
| US1-4 | HOLD | bf-888 (`Brownfield.GreenUnescWJRed`, the same src): `saltbuild EXIT=1`. `v19a_J`, `v19b_J`: one error each, at lines 79 and 88. |
| US1-5 | HOLD | `v19a_noLetIteT` 97, `v19b_noLetIteF` 106, `v19a_noLetLet` 115, `v19a_noDisp3` 124, `v19b_noDisp4` 133: one error each; `v19a_green` (142) and `v19b_green` (151): none. bf-888: exactly 7 errors (both orders: A 0, B 7), in exactly those 7 declarations, each `Application type mismatch` at column 14 (the CPS hypothesis `H` in `exact jWv H rfl rfl`; the pin named the line, not the column); 0 `Stack overflow`. |
| US1-6 | HOLD | 2 logs (bf-887, bf-888), inside S1's priced 2–4 for the skeleton half. |
| US1-7 | HOLD | `git diff --name-only --diff-filter=MDR fba54595^..HEAD` lists 0 files at this commit's parent. |

## Notes
- **Every error in bf-888 is in the SECOND order** (`error: <file>:<line>:<col>:`, A 0, B 7). A count in the first order alone
  would have read 0 errors from a red build: the both-orders rule (the fleet map's false zeros, rule 9) caught it, as it exists to.
- bf-888's log carried two absolute paths (lake's trace line and the lean command line); both were rewritten to the committed
  logs' form (`~/fleet/…`, `~/.elan/…`) before the commit; a count of the home-directory prefix reads 0 on both logs. **A finding, not repaired here:**
  two lines in earlier committed logs on this branch still carry the absolute toolchain path (`git grep` of the `.elan`
  toolchain prefix: 2 absolute, 133 in the `~/.elan` form). The branch is local (row 523's hold); they are owed a redaction
  before it is ever pushed.
- **For S2:** the dispatch was decided with LITERAL tags (1, 2) in the state. S2's tags are variables with a hypothesis (t = 1);
  the macro's `simp … <;> vomega` must decide `eq(t, 1)` from it (a seat card says a context fact does). Unmeasured.
- S1b (the spec over the tags, the precondition, the post) is next, pinned separately.
