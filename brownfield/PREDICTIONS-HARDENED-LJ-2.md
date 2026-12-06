# PREDICTIONS — STATUS-vir row 746, strlcpy's stage 4a: the HARDENED term compiled, at x86 (InstSvj, X86Svj)

Pinned 2026-12-05 by the 178th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. After RESULTS-HARDENED-LJ-1. Template: D6's and m2's stage 4a (RESULTS-HARDENED-UJ-3, 4/4; -MJ-2, 3/3). The
red's site is fixed in a dated addendum after the objects exist.

## Measured before the pin (scratch)
- tools/mk_strlcpy_cvj_s4.py (committed with this pin) into scratch: the stage 1–3 token renames plus `strlcpy_x86` →
  `strlcpy_x86j`; 11 tokens renamed in InstSvj, 23 in X86Svj; none renamed twice, the stale check by pattern (asserted). Its
  self-check (every renamed token mapped back): InstSvj 5 changed lines (the provenance, the `hbyte` binder on
  `strlcpy_cvj_compiled` and its pass to `svj_value_typed`), X86Svj 11 (the provenance, `hbyte` on `svj_noFaultP` and its pass to
  `strlcpy_cvj_safe`, `hbyte` on `strlcpy_x86j` and its passes to `svj_noFaultP` and `strlcpy_cvj_compiled`). Neither plain file
  declares a term-independent name, so nothing is imported from the plain twins (D6's `args_of_seg` case does not arise).
  tools/open_census.py over the two dry files: **0 findings**. `strlcpy_cvj_compiled`, `svj_noFaultP`, `strlcpy_x86j`,
  `InstSvj`, `X86Svj` occur 0 times in the tree (`git grep -w -F`, the generator excluded).

## The objects
`Brownfield/S2B/InstSvj.lean` (namespace S2BI: `strlcpy_cvj_compiled`) and `X86Svj.lean` (namespace S2BX: `svj_noFaultP`,
`strlcpy_x86j`), by the tool from InstSv and X86Sv.

## Predictions
| id | prediction |
|---|---|
| HL15 | The two committed files byte-equal to the dry run. |
| HL16 | ONE build (`Brownfield.S2B.X86Svj`, which imports InstSvj) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `strlcpy_cvj_compiled`, `svj_noFaultP` and `strlcpy_x86j` each = the plain statement's hypotheses plus `hbyte`, with the same conclusion over the hardened typed instance (`eTySj`, `Γsj`, `svjTr`); every axiom set within the three. |
| HL17 | **The red** (attempts/X86SvjMutB.lean, audit): `hbyte` dropped from `strlcpy_x86j`'s application of `strlcpy_cvj_compiled`: **ONE error** there; the site in the addendum. |
| HL18 | Budget ≤ 3 logs at P2 (the green, the red, one spare). `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a hypothesis beyond `hbyte`; a conclusion that differs from the plain one beyond the hardened term's names; an axiom beyond the
three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 16:42 PST, before the red is built)
- **bf-618** (`Brownfield.S2B.X86Svj`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, no warning in either file;
  InstSvj (1.0 s) and X86Svj (1.0 s) built; `strlcpy_cvj_compiled`, `svj_noFaultP`, `strlcpy_x86j` on [propext,
  Classical.choice, Quot.sound]. GREEN at the first build.
- **The red** attempts/X86SvjMutB.lean: ` hbyte` dropped from line 73's application of `strlcpy_cvj_compiled` (`diff`: line 73
  only). **HL17's site: :73:120**, the first argument after the dropped one (`σ`), by the rule UJ-1's and this row's red A
  measured (bf-583, bf-616), derived by codepoint column from the red file. No prediction moves.
