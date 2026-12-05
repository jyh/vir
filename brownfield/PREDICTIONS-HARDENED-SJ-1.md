# PREDICTIONS — STATUS-vir row 743, sum_copy's stages 1+2: the typed hardened instance and its value carried onto it

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. Stage 0 is
DONE (RESULTS-HARDENED-SJ-0b, 4/4: `SFJ.greenF` is the plain claim byte for byte). Template: the c-ares stages 1+2 (EJ-3, 5/5). The
red's site is fixed in a dated addendum before it is built.

## The objects (tools/mk_sumcopy_fcvj_s12.py, committed with this pin)
`Brownfield/S2B/TypedSfj.lean`, `StaticsSfj.lean`, `EnvSfj.lean`, `TransferSfj.lean` from the plain TypedSf, StaticsSf, EnvSf,
TransferSf by ordered renames: the plain family (`sf…`, `Γf`, `eTyF`, `ctlF_`, `ownF_`, `lift_tyF`) becomes `sfj…`, `Γsfj`,
`eTySfj`, `ctlSfj_`, `ownSfj_`, `lift_tySfj` (free in the tree; row 738 holds `Γfj`/`eTyFj`), `SF.` → `SFJ.`, the modules and the
TL term. **No proof edit:** sum_copy's hardened claim needs no new premise, so the transfer carries it unchanged. One docstring
edit (SY2's store count: the copy's store and T's 16 poison-fill stores). Dry run: self-check (names mapped back through an
injective inverse) differs only in the 4 provenance lines and that docstring; `tools/open_census.py --dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| SQ1 | The four committed files byte-equal to the dry run. |
| SQ2 | TypedSfj GREEN: `sfj_typedB` (the checker's decision on the HARDENED sum_copy, its 17 stores and 2 poison statements, not measured before) and the controls as for the plain term: `ctlSfj_untyped`, `ctlSfj_tint`, `ctlSfj_nostore` false, `ownSfj_untracked` true; `lift_tySfj` by `rfl`. |
| SQ3 | StaticsSfj, EnvSfj, TransferSfj GREEN at the first build that compiles them; `sfj_value_typed`'s statement is the plain `sf_value_typed`'s with the names mapped; every printed axiom set within the three; 0 `sorry`. |
| SQ4 | **The red** (attempts/TransferSfjMutB.lean, audit): `hf` dropped from `sfj_value_typed`'s application of `SFJ.greenF` (line 40): **ONE error** there, the argument `σ` standing where `hf` is expected; the site in the addendum. |
| SQ5 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
the checker refusing the hardened term (the fill stores or a poison statement outside the typing rules); a control flipping; an
axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 13:26 PST, before the red is built)
- **bf-546** (the four files): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; 19 axiom prints for the
  four files' declarations: 17 on [propext] (`sfj_typedB` and every control among them), 2 on [propext, Classical.choice, Quot.sound].
- **The red** attempts/TransferSfjMutB.lean: line 40 with `hf` dropped (`diff`: that line only). **SQ4's site: :40:58**, the
  argument `σ` standing where `hf` is expected, by codepoint column from the file. No prediction moves.
