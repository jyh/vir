# RESULTS — row 709 step 4, value stage CV1: p2's writer's two inner loops with their values (PREDICTIONS-CARES-VALUE-1, pinned at 1cd64e2)

Scored 2026-12-04 by the 165th vir head on local branch `brownfield-layer`. Proof: Brownfield/GreenCaresV1.lean (246 lines), green
at **bf-367** (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings in the file). The first cut was bf-366 (EXIT=1:
three faults, every `vrunV` step through). Reds were pinned at 6aa66f5 (attempts/CARES-V1-REDS.md) and run as bf-368..369.
**Score: 5 of 5 HOLD.**

## Verdicts
| id | verdict | the reading |
|---|---|---|
| CW1 | **HOLDS** | `c8V` (the count loop at block 8, len = `ofNat 64 c`) and `c19V` (the copy loop at block 19, q0 = `put q0 W fq`) close, each by strong induction on (z − p).toNat, on the pinned design: relational invariants `c + \|(lab s).1\| = C`, `W ++ (lab s).1 = Wf`, `(lab s).2 = Rst`, with s = name's bytes in [p, z), and one exit premise each. Axioms `[propext, Classical.choice, Quot.sound]` for both. The one hypothesis added to safety's d8/d19 is NoZ. |
| CW2 | **HOLDS** | `git diff b018b25 HEAD` over GreenCaresSafe, GreenUnescV1, GreenUnesc1, GreenStrlcpy1/2, GreenStrlcpyV1, Stepper and StepperV: 0 lines. New: `lab`, `TCV`, `rd_dot`, and three helpers, `lab_keep`, `lab_dot` and `lab_esc`, which is the bound exactly. The third, lab_esc, was added at bf-366's red: `simp only [lab]` left an `if True`. |
| CW3 | **HOLDS** | 8 `ite_cases`, 4 per lemma, at blocks 8, 10, 11, 12 and 19, 21, 22, 23. Each branch reads its Boolean: the zero (NoZ: p = z), the '.' (rd_dot), the backslash (rd_bs), and the lookahead's zero (NoZ: p + 1 = z). |
| CW4 | **HOLDS** | 246 lines ≤ 260; **4 builds** (bf-366 red, bf-367 green, bf-368..369 reds) ≤ 6, each at P2 through ../saltbuild.sh. |
| CW5 | **HOLDS** | A (`· omega` in place of NoZ at c8V's zero): `EXIT=1`, ONE error at :140, `omega could not prove the goal`, as pinned. B (W not extended at block 25's IH call): `EXIT=1`, THREE errors as pinned. Two are at :183 (`simp made no progress` on the length side, and the application type mismatch at hWf') and one at :184 (`rewrite failed`, put_snoc's pattern absent). The predicted axiom lines held: `sorryAx` on c8V only in A and on c19V only in B. |

## Disclosures
- **bf-366's faults** (the first cut, committed at e870388 before its build): (1) twice, `not_dec_true hc` applied with no expected
  type could not synthesize `Decidable` on T's `WPair.p8_32.hi.n` width form; the read-back is now typed first, as safety's
  `sext8_ne (not_dec_true hc)` is. (2) `simp only [lab, …]` in the count loop's escape left `if True then …`, so its omega failed;
  `lab_esc` replaced both escape simps.
- **bf-366's log** went into local commit 4ab13af carrying one LEAN_PATH home path. It was amended to b45de5f about 3 minutes
  later, redacted, and never pushed. The cause: vir's local pre-commit refusal was dead, because `core.hooksPath=.githooks` names a
  directory that no vir worktree has, so git ran no hook at all. `core.hooksPath` is now unset in vir's config, so the common
  hooks dir binds every worktree. The hook was driven red in this worktree (a home-path plant was refused, rc 1) and green (a
  tilde plant gave rc 0). The census at HEAD found two more logs with the same trace, bf-356 and bf-357, in the 164th head's
  commits deep in the branch. They are recorded for the branch's pre-push scrub, not rewritten here, because a rewrite would
  move every sha cited since.
