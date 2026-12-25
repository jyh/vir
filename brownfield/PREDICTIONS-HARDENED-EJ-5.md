# PREDICTIONS — STATUS-vir row 738, the 1.11.0 writer's stage 4a: the HARDENED writer's value and tight value through x86

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. Stages 0–3
are scored (RESULTS-HARDENED-EJ-0..4, 23/23). Template: the fixed writer's stage 4a (PREDICTIONS-HARDENED-FJ-6, 3/3); the 1.11.0
writer has a second x86 file the fixed writer does not (X86TightEv: the value in the TIGHT room, row 709's). The reds' sites are
fixed in a dated addendum before the reds are built.

## The objects (derived by tools/mk_cares_enc_cvj_s4.py, committed with this pin)
`Brownfield/S2B/X86Ej.lean` from X86Ev (`wv_noFaultPV`, `cares_p1_x86_value`) and `X86TightEj.lean` from X86TightEv
(`wv_noFaultPVT`, `cares_p1_x86_value_tight`), by ORDERED renames (`cares_p1_cv_value` → `cares_p1_cvj_value`,
`cares_p1_x86_value` → `cares_p1_x86j_value`, `EV.` → `EJ.`, `eEv` → `eEj`, the three module names, `eTyW` → `eTyWj`, `Γw` →
`Γwj`, and the `wv` family by PREFIX, so the local `hwv` stays); `hbyte` on each file's no-fault lemma and claim, passed at its three
uses. X86TightEv's prose names its plain twin X86Ev (a file) twice; kept. The tool's self-check: 11 changed lines per file after
mapping names back (the provenance line and 5 `hbyte` lines each way). `tools/open_census.py --dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| HN1 | Both files committed byte-equal to the dry run, GREEN at their first build: `cares_p1_x86j_value` and `cares_p1_x86j_value_tight` = the plain claims' hypotheses + `hbyte`, the same conclusion shape; the two no-fault lemmas and the two claims on the three axioms; 0 `sorry`. |
| HN2 | **Red 1** (attempts/X86EjMutB.lean, audit): `hbyte` dropped from `wj_noFaultPV`'s application of `EJ.cares_p1_cvj_value`: **ONE error** there (the argument `σ` standing where `hbyte` is expected). |
| HN3 | **Red 2** (attempts/X86TightEjMutB.lean, audit): `hbyte` dropped from `wj_noFaultPVT`'s application of `EJ.cares_p1_cvj_value_tight`: **ONE error** there, likewise. The sites of both reds in the addendum. |
| HN4 | Budget ≤ 4 logs at P2 (one green build of both files, two reds, one spare). `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
the x86 composition needing a premise beyond `hbyte` for the hardened term (the poison statements' lowering); an axiom beyond the
three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the build, the reds' sites (2026-12-05 12:53 PST, before the reds are built)
- **bf-531** (X86Ej, X86TightEj): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; `wj_noFaultPV`,
  `cares_p1_x86j_value`, `wj_noFaultPVT` and `cares_p1_x86j_value_tight` on [propext, Classical.choice, Quot.sound].
- **Red 1** attempts/X86EjMutB.lean: line 32 with `hbyte` dropped from `wj_noFaultPV`'s application (`diff`: that line only).
  **HN2's site: :32:100**, the argument `σ` standing where `hbyte` is expected (the fixed writer's :32:103 less 3 characters).
- **Red 2** attempts/X86TightEjMutB.lean: line 31 with `hbyte` dropped from `wj_noFaultPVT`'s application (`diff`: that line
  only). **HN3's site: :31:106**, likewise. Both by codepoint column from the files. No prediction moves.
