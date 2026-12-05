# PREDICTIONS — STATUS-vir row 745, p1's stage 4a: the HARDENED sudo VULNERABLE loop through x86 (by G)

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any Lean for it. After RESULTS-HARDENED-UPJ-0 (6/6) and -UPJ-1 (4/5). Template: D6's stage 4a (RESULTS-HARDENED-UJ-3, 4/4) and
c-ares's X86Fj (G's application kept with its `#stmt_id` check). The red's site is fixed in a dated addendum before it is built.

## Measured before the pin (scratch; not predictions)
tools/mk_unesc_p1_cvj_s4.py (committed with this pin) into scratch: 27 tokens renamed, none twice; the stale check (by pattern:
`up`, `Up`, `UP`, `Γp`, `SRCP` not followed by their `j`, and the plain module and claim names) clean; its self-check finds the
provenance line, the two `hbyte` binders and the three `hbyte` arguments (11 changed lines), nothing else. tools/open_census.py:
0 findings. `unesc_p1_x86j_value`, `upj_noFaultPV`, `X86Upj` occur 0 times in the tree.

## The object
`Brownfield/S2B/X86Upj.lean` by the tool from X86Up: `upj_noFaultPV` (S3's NoFaultP from the hardened p1 value triple's safety
half) and `unesc_p1_x86j_value` (ONE application of G, `S3.B.G.compile_x86_noovf`, and ONE rewrite by `upj_value_typed`), each
with `hbyte`; the `#stmt_id G unesc_p1_x86j_value` check kept.

## Predictions
| id | prediction |
|---|---|
| HP12 | X86Upj committed byte-equal to the dry run, GREEN at its first build: `unesc_p1_x86j_value`'s statement = `unesc_p1_x86_value`'s plus the `hbyte` binder (the name aside), the same conclusion; `upj_noFaultPV` and it on [propext, Classical.choice, Quot.sound]; 0 `sorry`; the `#stmt_id` check passes (an info line, no error). |
| HP13 | **The red** (attempts/X86UpjMutB.lean, audit): `hbyte` dropped from `unesc_p1_x86j_value`'s application of `upj_noFaultPV`: **ONE error** there; the site in the addendum. |
| HP14 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a hypothesis beyond `hbyte`; a changed conclusion; `#stmt_id` failing (G's statement and the instance's no longer match up to the
one allowance); an axiom beyond the three; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 15:54 PST, before the red is built)
- **bf-597** (target X86Upj): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; X86Upj 2.6 s; `upj_noFaultPV` and
  `unesc_p1_x86j_value` on [propext, Classical.choice, Quot.sound]; `#stmt_id`: `unesc_p1_x86j_value: IDENTICAL (the allowance fired
  1 time(s))`. The statement against `unesc_p1_x86_value`'s (scratch stmt_diff.py, the plain side renamed `eTyUp`/`Γp`/`upTr`): the
  name and one inserted `hbyte` binder. GREEN at the first build.
- **The red** attempts/X86UpjMutB.lean: ` hbyte` dropped from line 82's application of `upj_noFaultPV` by `sed` (`diff`: line 82
  only). **HP13's site: :82:71**, the first argument after the dropped one (`σ`), by the rule UJ-1's red measured (bf-583), derived
  by codepoint column from the red file. No prediction moves.
