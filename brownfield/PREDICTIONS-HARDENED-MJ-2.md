# PREDICTIONS — STATUS-vir row 745, m2's stage 4a: the HARDENED m2 mutant through x86 (by G), its safety and its value

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. After RESULTS-HARDENED-MJ-0 (6/6) and -MJ-1 (5/5). Template: p1's stage 4a (RESULTS-HARDENED-UPJ-2, 3/3). The
red's site is fixed in a dated addendum before it is built.

## Measured before the pin (scratch; not predictions)
tools/mk_unesc_m2_cvj_s4.py (committed with this pin) into scratch: 26 and 29 tokens renamed, none twice; stale check by pattern
clean; its self-check finds in X86Mj the provenance line, two `hbyte` binders (after each `hzc`) and two `hbyte` arguments (7
changed lines), in X86MjV the provenance line, two binders and three arguments (11), nothing else. tools/open_census.py: 0
findings. `unesc_m2_x86j`, `unesc_m2_x86j_value`, `mj_noFaultPV`, `X86Mj`, `X86MjV` occur 0 times in the tree; `mj_noFaultP` occurs
once, in TransferMj's prose (its docstring names the stage-4 lemma), not as a declaration.

## The objects
`Brownfield/S2B/X86Mj.lean` (`mj_noFaultP` from `unesc_m2_cvj_safe`; `unesc_m2_x86j`, the m2 mutant's x86 claim under the caller's
sizing `hzc`) and `X86MjV.lean` (`mj_noFaultPV` from the value triple; `unesc_m2_x86j_value`, ONE application of G and ONE rewrite
by the hardened value transfer), each with `hbyte`; both `#stmt_id` checks kept (X86Mj's with `noallow`, as the plain).

## Predictions
| id | prediction |
|---|---|
| HM12 | Both files committed byte-equal to the dry run, GREEN at their first build (ONE build, both targets): `unesc_m2_x86j`'s and `unesc_m2_x86j_value`'s statements = the plain ones plus the `hbyte` binder (the names aside); the four theorems on [propext, Classical.choice, Quot.sound]; 0 `sorry`; both `#stmt_id` lines read as the plain ones do (X86MjV: IDENTICAL, the allowance once; X86Mj: its `noallow` verdict unchanged from X86Mv's). |
| HM13 | **The red** (attempts/X86MjVMutB.lean, audit): `hbyte` dropped from `unesc_m2_x86j_value`'s application of `mj_noFaultPV`: **ONE error** there (a tactic-mode use); the site in the addendum. |
| HM14 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a hypothesis beyond `hbyte`; a changed conclusion; a `#stmt_id` verdict different from the plain file's; an axiom beyond the
three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 16:10 PST, before the red is built)
- **bf-607** (targets X86Mj, X86MjV): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; X86Mj 2.5 s, X86MjV 2.5 s;
  `mj_noFaultP`, `unesc_m2_x86j`, `mj_noFaultPV`, `unesc_m2_x86j_value` on [propext, Classical.choice, Quot.sound]; `#stmt_id`:
  `unesc_m2_x86j: IDENTICAL (the allowance fired 0 time(s))` and `unesc_m2_x86j_value: IDENTICAL (the allowance fired 1 time(s))`,
  the plain files' verdicts (read from the earlier logs: X86Mv 0, X86MvV 1). Each statement against its plain twin (stmt_diff.py;
  `unesc_m2_x86` is term-mode, its statement ends at ` :=`): the name and one inserted `hbyte` binder. GREEN at the first build.
- **The red** attempts/X86MjVMutB.lean: ` hbyte` dropped from line 78's application of `mj_noFaultPV` (inside the tactic block's
  `obtain`) by `sed` (`diff`: line 78 only). **HM13's site: :78:62**, the first argument after the dropped one (`σ`), by UJ-1's
  measured rule (bf-583), derived by codepoint column from the red file. No prediction moves.
