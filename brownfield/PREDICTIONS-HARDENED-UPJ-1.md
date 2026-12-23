# PREDICTIONS — STATUS-vir row 745, p1's stages 1 + 2 and 3: typed, statics, env, the value on the typed instance, in range (HARDENED)

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them (the one measurement below is an attempts/ copy of the DRY stage-3 file, built before this pin and committed
with it). After RESULTS-HARDENED-UPJ-0 (6/6). Templates: D6's stages 1 + 2 and 3 (RESULTS-HARDENED-UJ-1, 5/5; -UJ-2, 2/4, whose
miss this pin answers from the first draft). The reds' sites are fixed in a dated addendum after the objects exist.

## Measured before the pin (scratch, and one log)
- tools/mk_unesc_p1_cvj_s123.py (committed with this pin) into scratch: token renames printed (24, 20, 14, 14, 20, 10 per file;
  `Γp` → `Γpj` and `SRCP` → `SRCPJ` exactly; none renamed twice, asserted); its self-check finds the provenance line in every file,
  TransferUpj's two `hbyte` lines, and in SrcUpj the StepJ import and the 15 `vrunRSN` → `vrunRSNJ` lines, nothing else.
  tools/open_census.py over the six dry files: 0 findings. `Γpj`, `SRCPJ`, `eTyUpj`, `upj_typedB`, `upj_compile_noovf`,
  `upj_value_typed`, `unesc_p1_cvj_srcInRange`, `upj_srcInRange_typed` occur 0 times in the tree.
- **bf-592** (audit, attempts/SrcUpjHB9.lean: the dry SrcUpj with `Elab.async false` and `y9R` alone under `#count_heartbeats in
  set_option maxHeartbeats 3000000 in`): `saltbuild EXIT=0`; **`y9R` used 203,091 heartbeats** (block 9 holds a poison statement in
  each arm of its `o + 1 = 0` test, the shape of D6's `y12R`, 214,199 in bf-585); every other declaration built at the default.
  So the generator is run with `--budget 400000 --reading 203,091`: ONE disclosed `set_option maxHeartbeats 400000 in` before
  `y9R`'s docstring, two added lines against the no-budget dry run (`diff`).

## The objects
`Brownfield/S2B/TypedUpj.lean`, `StaticsUpj`, `EnvUpj`, `TransferUpj` (stages 1 + 2), `SrcUpj`, `SrcTypedUpj` (stage 3), by the tool
from TypedUp … SrcTypedUp: token renames (`Up` → `Upj`, `up` → `upj`, `UP` → `UPJ`, `Γp` → `Γpj`, `SRCP` → `SRCPJ`, the stage-0
modules and claim), `hbyte` on `upj_value_typed` passed to `unesc_packed_p1_cvj_value`, `vrunRSNJ` for `vrunRSN` (15), the StepJ
import, and the disclosed budget on `y9R`.

## Predictions
| id | prediction |
|---|---|
| HP7 | The six committed files byte-equal to the budgeted dry run. |
| HP8 | ONE build (the six modules as targets) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `upj_typedB` and the controls as for the plain loop (`ctlUpj_untyped` false, `ctlUpj_bits` false, `ctlUpj_nostore` FALSE, `ownUpj_untracked` true; `lift_tyUpj` by `rfl`); `upj_value_typed` = the plain theorem's hypotheses plus `hbyte`; `unesc_p1_cvj_srcInRange` and `upj_srcInRange_typed` the plain claims renamed (no byte premise); every printed axiom set within the three. No declaration other than `y9R` needs a budget. |
| HP9 | **Red A** (attempts/TransferUpjMutB.lean, audit): `hbyte` dropped from `upj_value_typed`'s application of `unesc_packed_p1_cvj_value`: **ONE error** there; the site in the addendum. |
| HP10 | **Red B** (attempts/SrcUpjMutL.lean, audit): `hLf` weakened to `Lf ≤ 2 ^ 63` in `unesc_p1_cvj_srcInRange`'s statement only: **ONE error**, at the claim's use of `hLf` (`y0R`'s argument); the site in the addendum. |
| HP11 | Budget ≤ 5 logs at P2 (bf-592 the measurement, the green, the two reds, one spare). `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
the typed checker refusing the hardened term; a hypothesis beyond `hbyte`; another declaration over budget; an axiom beyond the
three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build is RED by a renamer miss; the repair (2026-12-05 15:51 PST, before the repair build)
- **bf-593** (the first build, the six modules as targets): `saltbuild EXIT=1`, ONE error: **StaticsUpj :50:94 `Unknown identifier
  Γp.length`**. The token regex reads `Γp.length` as ONE token, so the exact rule `Γp` → `Γpj` missed it, and the stale check (exact
  tokens `Γp`, `SRCP`) could not see it: a needle defect of mine. `upj_hlen` built on `sorryAx`; StaticsUpj's importers (EnvUpj,
  TransferUpj, SrcTypedUpj) were not built; TypedUpj and SrcUpj were (SrcUpj 41 s, `y9R` and the claim on the three axioms, under
  the pinned budget). **HP8 is FALSE as worded at the first build.** HP7 held at commit (the dry run carried the same defect).
  The log carried one LEAN_PATH home path, redacted by `sed` before any commit.
- **The repair:** tools/mk_unesc_p1_cvj_s123.py renames any `Γp.`-prefixed token to `Γpj.`, and its stale check now refuses ANY
  token matching `Γp(?!j)` or `SRCP(?!J)`. A census of the six committed files for such tokens found exactly the one. The
  regenerated files differ from the committed ones in StaticsUpj line 50 only (`diff`); the pin's measured section's StaticsUpj
  rename count reads 20 and is 21 with the fix. Wrong if the repaired build errs anywhere. The reds' sites follow in ADDENDUM 2.

## ADDENDUM 2 — the repaired build, the reds' sites (2026-12-05 15:52 PST, before the reds are built)
- **bf-594** (the six modules as targets, the repair of ADDENDUM 1): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 17
  axiom sets on [propext] (TypedUpj's checks and controls, StaticsUpj's, the links), and `y12R`, `y9R`, `y3B`, `y3R`, `y1R`,
  `unesc_p1_cvj_srcInRange`, `upj_compile_noovf`, `upj_value_typed`, `upj_srcInRange_typed` on [propext, Classical.choice,
  Quot.sound]. No declaration but `y9R` carries a budget.
- **Red A** attempts/TransferUpjMutB.lean: ` hbyte` dropped from line 49's application by `sed` (`diff`: line 49 only).
  **HP9's site: :49:105**, the first argument after the dropped one (`σ`), by the rule UJ-1's red measured (bf-583).
- **Red B** attempts/SrcUpjMutL.lean: line 213 (the claim's `hLf`, not the section variable at line 49) with `2 ^ 60` → `2 ^ 63`
  (`diff`: that line only). **HP10's site: :216:32**, the `hLf` argument of `y0R` in the claim's proof, by the rule UJ-2's red
  measured (bf-587 at :263:32). Both derived by codepoint column from the red files. No prediction moves.
