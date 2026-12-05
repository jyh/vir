# PREDICTIONS — STATUS-vir row 743, sum_copy's stage 4a: the HARDENED sum_copy through x86

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stages 0–3
are DONE (RESULTS-HARDENED-SJ-0b, SJ-1, SJ-2b). The red's site is fixed in a dated addendum before it is built.

## The object (tools/mk_sumcopy_fcvj_s4.py, committed with this pin)
`Brownfield/S2B/X86Sfj.lean` from X86Sf (`sf_noFaultP`, `sumcopy_x86`) by renames only: the modules, `SF.` → `SFJ.`, the
sum_copy family → `sfj…`/`Γsfj`/`eTySfj`, `sumcopy_x86` → `sumcopy_x86j`. No proof edit: stages 0–3 carry the plain hypotheses.
Dry run: the self-check (names mapped back) differs only in the provenance line; `tools/open_census.py --dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| SY1 | X86Sfj byte-equal to the dry run. |
| SY2 | GREEN at its first build: `sfj_noFaultP` and `sumcopy_x86j` on the three axioms, 0 `sorry`; `sumcopy_x86j`'s statement is `sumcopy_x86`'s with the names mapped (token diff): **hardened sum_copy through x86 under exactly the plain hypotheses**. |
| SY3 | **The red** (attempts/X86SfjMutB.lean, audit): `hf` dropped from line 25's application of `SFJ.greenF`: **ONE error, `Application type mismatch`, at the argument `σ` standing where `hf` is expected** — the same lemma and argument structure as SJ-1's measured :40:58 (SJ-2b's lesson: an analog transfers only within one lemma's argument structure); the column in the addendum. |
| SY4 | Budget ≤ 2 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
an x86 premise the hardened term needs beyond the plain ones (the 16 fill stores' lowering, the poison statements'); an axiom beyond
the three; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 13:32 PST, before the red is built)
- **bf-551** (`saltbuild EXIT=0`): GREEN at the FIRST build, 0 errors in both orders, 0 `sorry`; `sfj_noFaultP` and
  `sumcopy_x86j` on [propext, Classical.choice, Quot.sound]; a token diff of `sumcopy_x86j`'s statement against `sumcopy_x86`'s:
  614 tokens each, only the program's names (`eTyF` 12, `Γf` 11, `sfTr` 1) and the theorem's.
- **The red** attempts/X86SfjMutB.lean: line 25 with `hf` dropped (`diff`: that line only). **SY3's site: :25:62**, the argument
  `σ` where `hf` is expected, by codepoint column from the file. No prediction moves.
