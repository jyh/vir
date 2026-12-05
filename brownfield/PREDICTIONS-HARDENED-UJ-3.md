# PREDICTIONS — STATUS-vir row 745, D6's stage 4a: the HARDENED sudo FIXED loop through x86

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. After RESULTS-HARDENED-UJ-0 (8/8), -UJ-1 (5/5) and -UJ-2 (2/4: one disclosed budget on `y12R`). Template: row
738's fixed-writer stage 4a (PREDICTIONS-HARDENED-FJ-6). The red's site is fixed in a dated addendum after the objects exist and
before the red is built.

## Measured before the pin (scratch; not predictions)
tools/mk_unesc_d6_cvj_s4.py (committed with this pin) into scratch: renames printed; no plain name survives (asserted; the one
allowed token is the file name `X86Uv's` in a docstring); its self-check finds in InstUj the provenance line and the two `hbyte`
edits, and in X86Uj the provenance line, the docstring bullet, the X86Uv import, the four `hbyte` edits, and the removed
`args_of_seg` declaration and its `#print axioms` line, nothing else. X86Uv declares `args_of_seg` (term-independent) in the
shared namespace S2BX, so a renamed twin would redeclare it: X86Uj imports X86Uv and uses that lemma. tools/open_census.py over
the two dry files: 0 findings. `unesc_x86j`, `uj_noFaultP`, `unesc_cvj_compiled`, `InstUj`, `X86Uj` occur 0 times in the tree.

## The objects
`Brownfield/S2B/InstUj.lean` and `X86Uj.lean` by the tool: renames (`unesc_cv_compiled` → `unesc_cvj_compiled`, `unesc_x86` →
`unesc_x86j`, `UV.` → `UJ.`, `uv` → `uj`, `Uv` → `Uj`, `eTyU` → `eTyUj`, `Γu` → `Γuj`, the safety claim), `hbyte` on
`unesc_cvj_compiled`, `uj_noFaultP` and `unesc_x86j`, passed at each of their uses (to `uj_value_typed`, `unesc_packed_cvj_safe`,
`uj_noFaultP`, `unesc_cvj_compiled`).

## Predictions
| id | prediction |
|---|---|
| HU18 | The two committed files byte-equal to the dry run. |
| HU19 | InstUj and X86Uj GREEN at their first build (ONE build, X86Uj as target): `unesc_x86j`'s statement = the plain `unesc_x86`'s plus the `hbyte` binder (the name aside), the same conclusion; `unesc_cvj_compiled`, `uj_noFaultP` and `unesc_x86j` on [propext, Classical.choice, Quot.sound]; 0 `sorry`; no declaration of `args_of_seg` in X86Uj. |
| HU20 | **The red** (attempts/X86UjMutB.lean, audit): `hbyte` dropped from `unesc_x86j`'s application of `unesc_cvj_compiled`: **ONE error** there; the site in the addendum. |
| HU21 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a hypothesis beyond `hbyte`; a changed conclusion; an axiom beyond the three; a heartbeat limit (X86Uj builds over SrcUj, whose
`y12R` carries UJ-2's disclosed budget, which is not inherited by importers); this file edited after the objects exist, except the
addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 15:44 PST, before the red is built)
- **bf-588** (target X86Uj): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; InstUj 0.9 s, X86Uj 1.0 s;
  `unesc_cvj_compiled`, `uj_noFaultP`, `unesc_x86j` on [propext, Classical.choice, Quot.sound]. GREEN at the first build.
  `unesc_x86j`'s statement against `unesc_x86`'s (scratch stmt_diff.py, the plain side renamed `eTyU`/`Γu`/`uv`): the name and one
  inserted `hbyte` binder, nothing else. X86Uj declares no `args_of_seg` (`grep -c` 0).
- **The red** attempts/X86UjMutB.lean: X86Uj with ` hbyte` dropped from line 82's application of `unesc_cvj_compiled` by `sed`
  (`diff`: line 82 only). **HU20's site: :82:122**, the first argument after the dropped one (`σ`), by the rule UJ-1's red measured
  (bf-583 at :45:93), derived by codepoint column from the red file. No prediction moves.
