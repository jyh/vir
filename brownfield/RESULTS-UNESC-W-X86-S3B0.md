# RESULTS-UNESC-W-X86-S3B0 — STATUS-vir row 827, stage S3b0: the dispatch rule with the load's region facts kept

Scored 2026-12-06 by the 200th vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-X86-S3B0 (pin 67bb13a5,
ADDENDUM 1 90169340 before bf-911, ADDENDUM 2 24790b9f before bf-913). **The helm's condition rides with every use of this rule:
under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the
program is not byte-for-byte sudo's caller.** The rule names no program and no tag.

## Verdict: the rule holds; the pin's witnesses did not reach the axis at first (ADDENDUM 1), and two red SITES were missed
`S2B/SrcDispR.lean`'s `srcR_dispR` gives a dispatch's rest the read's region bound `(0 ≤ j₁ ∧ j₁ < m₁) ∨ (0 ≤ j₂ ∧ j₂ < m₂)`; its
stepper `vrunRSNJGDR` finds the lookup facts BY CAP in both context orders, and omega splits the disjunction (bf-912, green). The
bound is load-bearing: the same witnesses are red on S3a's stepper (bf-911), and red again when one region's length is unbounded
(R1) or the third arm's index is not negative (R2, the rule refuses and the fallback gives no bound) (bf-913).

| id | verdict | evidence |
|---|---|---|
| S3B0-1 | **SUPERSEDED** by S3B0-1b (the files were regenerated under ADDENDUM 1) | — |
| S3B0-1b | **HOLDS** | A fresh regeneration into scratch: `S3b0DispRArm.lean` (3,210 B), `S3b0DispRRed.lean` (2,754 B) and the printout (2 lines) each `cmp` 0. |
| S3B0-2 | **HOLDS as written, but OFF THE AXIS** (ADDENDUM 1) | bf-909: `saltbuild EXIT=1`, 2 errors (`:L:C: error` 2, `^error:` 0) at 23:86 and 35:86, "unsolved goals", case `refine_4` (srcR_disp's rest), no bound. The pinned rest was a `ret` of a prim, which no stepper of the family closes (StepJ closes a `ret` only when prim-free), so this red would have held WITH the bound. |
| S3B0-3 | **MISSED** (EXIT=1; superseded by S3B0-3b) | bf-910: `^error:` 7. `ldArmR_bound`'s `hvs'` had no signature in reach ("Unknown constant `VIRL1.Sig.C.cap`", 41:42; its `by` 42:57). D1/D2 (143:86, 155:86) left the rest open WITH `0 ≤ 0 + o ∧ 0 + o < ↑m₁ ∨ …` (and its `o + 1 − 1` twin) in context: the rule applied, by cap, in both orders, before any omega. |
| S3B0-2b | **HOLDS in count, message and axis; SITE MISSED** | bf-911: `saltbuild EXIT=1`, exactly 2 errors (`:L:C:` 2, `^error:` 0), "unsolved goals", residual `inRange (o + 6917529027641081856) = true`, no bound in context; at **25:2 and 37:2** (the `vrunRSNJGD` lines), not the pinned 24:134 and 36:134: the load's nested `hinr` ends unsolved, which is logged and sorried, so the load's `refine` commits and the error sits at the macro's call site. |
| S3B0-3b | **HOLDS** | bf-912 `Brownfield.S2B.SrcDispR`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings in the file, 9 s wall (the call's own clock, queue included). Its own 4 axiom lines (162–165), each `[propext, Classical.choice, Quot.sound]`: `ldArmR_bound`, `ldArm_neg`, `dispR_head_bound`, `srcR_dispR`. D1 and D2 close inside the EXIT=0. |
| S3B0-4b | **SUPERSEDED** by S3B0-4c (ADDENDUM 2, before bf-913) | — |
| S3B0-4c | **HOLDS** | bf-913 (after bf-912's EXIT=0): `saltbuild EXIT=1`, exactly 2 errors (`:L:C:` 2, `^error:` 0), "unsolved goals", residual `inRange (o + 6917529027641081856) = true`: **22:2** R1 with the read's disjunction IN context (m₂ unbounded), **35:2** R2 with none (`by decide` refused `0 < 0`, so `srcR_dispR`'s `refine` failed and the fallback ran). |
| S3B0-5b | **HOLDS** (over the first estimate, as ADDENDUM 1 said) | 5 logs: bf-909, bf-910, bf-911, bf-912, bf-913; one over the 2–4 estimate. |
| S3B0-6 | **HOLDS** | `git diff --name-only --diff-filter=MDR 67bb13a5^..HEAD`: 0 files (control: `--diff-filter=A` lists the stage's added files, 10 before this file and bf-913's log). |

## What this gives S3b
- **from and d7 now re-bound through the dispatch**: at b3 the read's index is `0 + toIntS d7`, so the strlen loop's measure
  `(2^60 − d7.toNat)` has its step (`toNat_lt_of_idx` on the disjunct, both lengths ≤ 2^60); at b19 and b22 the index is
  `(from + 1) − 1` / `from`, so `from + 1 ≤ max(L1, L2) ≤ 2^60` after the read.
- **Two lessons for the block lemmas**, each now in this file's record: a prim `ret` is closed by hand after the run (the block
  lemmas' `all_goals first | exact srcR_ret …`), and a stage-3 red's site is the stepper's line, its message the residual side
  condition: a nested `by hinr` that ENDS UNSOLVED commits its rule (bf-911, bf-913 R1), while `by decide` refusing `0 < 0` made
  `srcR_dispR`'s `refine` fail and the fallback run (bf-913 R2: no disjunction in context, no decide error, 2 errors in all).
  Measured for those two tactics only: a seat card records a nested `simp <;> omega` whose failure COMMITTED, so which
  failures fall back is per tactic, not a rule (ADDENDUM 2's "a nested `by` that THROWS … still fails its refine" is measured
  for `by decide` alone; `by assumption` unmeasured).
