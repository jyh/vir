# PREDICTIONS — STATUS-vir row 735 stage 4a: the HARDENED count through x86

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stages 0a–3
are scored (RESULTS-HARDENED-KJ-0..2: 7/7, 5/5, 4/4). The red's site is fixed in a dated addendum before the red is built.
Template: row 734's stage 4a (PREDICTIONS-HARDENED-ZV-3: X86Zj, green at its first build).

## The object (derived by tools/mk_cares_count_cvj_s4.py, committed with this pin)
`Brownfield/S2B/X86Kj.lean` from X86Kv by ORDERED renames (`cares_count_cv_value` → `cares_count_cvj_value`,
`cares_count_x86_value` → `cares_count_x86j_value`, `KV.` → `KJ.`, `eTyK` → `eTyKj`, `Γk` → `Γkj`, then `kv` → `kj` and `Kv` → `Kj`),
one provenance line, and by hand: `hbyte` on `kj_noFaultPV` and `cares_count_x86j_value` (beside `hK`), passed at its three uses
(the L2 value triple, `kj_noFaultPV`, `kj_value_typed`); the docstring names it.

## Measured before the pin (a dry run in scratch; not predictions)
The tool's map-back check: 13 changed lines (the provenance line; per binder and use, one − and one +; the docstring line).
tools/open_census.py `--dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| HQ1 | X86Kj committed byte-equal to the dry run, and GREEN at its first build: `cares_count_x86j_value` = the plain `cares_count_x86_value`'s hypotheses + `hbyte`, the same conclusion shape (DONE with cntK as a `bits 32` word, or the resource exit); `kj_noFaultPV` and it on the three axioms; 0 `sorry`. |
| HQ2 | **The red** (attempts/X86KjMutB.lean, audit): `hbyte` dropped from `kj_noFaultPV`'s application of `cares_count_cvj_value`: **ONE error** there (the site in the addendum). |
| HQ3 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a G application that needs a premise `hbyte` does not supply (then the hardened term's no-fault half is not the value triple's: a
finding); an axiom beyond the three.

## ADDENDUM 1 — the build, the red's site (2026-12-05 11:51 PST, before the red is built)
- **bf-500** (X86Kj): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; `kj_noFaultPV` and
  `cares_count_x86j_value` on [propext, Classical.choice, Quot.sound].
- **The red** attempts/X86KjMutB.lean: line 30 with `hbyte` dropped from `kj_noFaultPV`'s application (`diff`: that line only).
  **HQ2's site: :30:86**, the argument `σ` now standing where `hbyte` is expected; the column by the codepoint rule that
  reproduces HX2's measured :29:87 on X86ZjMutB. No prediction moves.
