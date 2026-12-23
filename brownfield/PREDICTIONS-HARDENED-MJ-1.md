# PREDICTIONS — STATUS-vir row 745, m2's stages 1 + 2 and 3: typed, statics, env, the value transfer, in range (HARDENED)

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them (the one measurement below is an attempts/ copy of the DRY stage-3 file, built before this pin and committed with
it). After RESULTS-HARDENED-MJ-0 (6/6). Template: p1's stages 1–3 (PREDICTIONS-HARDENED-UPJ-1, whose renamer miss the stale check
here searches by pattern). The reds' sites are fixed in a dated addendum after the objects exist.

## Measured before the pin (scratch, and one log)
- tools/mk_unesc_m2_cvj_s123.py (committed with this pin): token renames printed, none twice; stale check by pattern. **Its FIRST dry
  run left m2's typed names (`eTyM`, `lift_tyM`, `ctlM_untyped`, `ctlM_bits`, `ctlM_nostore`, `ownM_untracked`, `ctlM_ok2_big`)
  unrenamed, because they carry no `Mv`: tools/open_census.py read 7 REDECLARED in `Brownfield.S2BS`.** The tool now renames them
  (`eTyMj`, `lift_tyMj`, `ctlMj_…`, `ownMj_…`) and its stale check refuses the old forms; the second dry run: 24, 22, 14, 12, 11,
  21, 10 tokens renamed per file; the census over the seven files: **0 findings**. The self-check finds the provenance line in every
  file, TransferMjV's two `hbyte` lines, and in SrcMj the StepJ import and the 12 `vrunRSN` → `vrunRSNJ` lines, nothing else.
  `Γmj`, `SRCMJ`, `eTyMj`, `mj_typedB`, `mj_compile_noovf`, `mj_value_typed`, `unesc_m2_cvj_srcInRange`, `mj_srcInRange_typed`,
  `TransferMjV` occur 0 times in the tree.
- **bf-603** (audit, attempts/SrcMjHB8.lean: the dry SrcMj, which the rename fix did not change (`cmp`), with `Elab.async false` and
  `y8R` alone under `#count_heartbeats in set_option maxHeartbeats 3000000 in`): `saltbuild EXIT=0`; **`y8R` used 190,531
  heartbeats, under 200000** (block 8 holds a statement in each arm; D6's y12R read 214,199, p1's y9R 203,091). So **no budget**:
  the generator runs without `--budget`.

## The objects
`Brownfield/S2B/TypedMj.lean`, `StaticsMj`, `EnvMj`, `TransferMj`, `TransferMjV` (stages 1 + 2), `SrcMj`, `SrcTypedMj` (stage 3), by
the tool from TypedMv … SrcTypedMv: token renames, `hbyte` on the value transfer (TransferMjV) passed to `unesc_m2_cvj_value`,
`vrunRSNJ` for `vrunRSN` (12), the StepJ import.

## Predictions
| id | prediction |
|---|---|
| HM7 | The seven committed files byte-equal to the second dry run. |
| HM8 | ONE build (the seven modules as targets) GREEN at the first build: 0 errors in both orders, 0 `sorry`; `mj_typedB` and the controls as for the plain loop (`ctlMj_untyped`, `ctlMj_bits`, `ctlMj_nostore`, `ctlMj_ok2_big` false; `ownMj_untracked` true; `lift_tyMj` by `rfl`); the value transfer = the plain theorem's hypotheses plus `hbyte`; `unesc_m2_cvj_srcInRange` and `mj_srcInRange_typed` the plain claims renamed; every axiom set within the three. No declaration carries a budget; `y8R` builds at the default (the named risk: its measured margin is 9,469 heartbeats, and `#count_heartbeats` counts the kernel too). |
| HM9 | **Red A** (attempts/TransferMjVMutB.lean, audit): `hbyte` dropped from the value transfer's application of `unesc_m2_cvj_value`: **ONE error** there; the site in the addendum. |
| HM10 | **Red B** (attempts/SrcMjMutL.lean, audit): `hLf` weakened to `Lf ≤ 2 ^ 63` in `unesc_m2_cvj_srcInRange`'s statement only: **ONE error**, at the claim's use of `hLf`; the site in the addendum. |
| HM11 | Budget ≤ 5 logs at P2 (bf-603 the measurement, the green, two reds, one spare). `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
the typed checker refusing the hardened term; a hypothesis beyond `hbyte`; `y8R` over the limit (then UJ-2's repair, measured);
an axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the reds' sites (2026-12-05 16:06 PST, before the reds are built)
- **bf-604** (the seven modules as targets): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all seven built; 17 axiom sets
  on [propext], and `mj_compile_noovf`, `mj_value_typed`, `y9R`, `y8R`, `y1B`, `y1R`, `unesc_m2_cvj_srcInRange`,
  `mj_srcInRange_typed` on [propext, Classical.choice, Quot.sound]. `y8R` built at the default budget. GREEN at the first build.
- **Red A** attempts/TransferMjVMutB.lean: ` hbyte` dropped from line 32's application of `unesc_m2_cvj_value` by `sed` (`diff`:
  line 32 only). **HM9's site: :32:89**, the first argument after the dropped one (`σ`), by UJ-1's measured rule (bf-583).
- **Red B** attempts/SrcMjMutL.lean: line 180 (the claim) with `2 ^ 60` → `2 ^ 63` (`diff`: that line only). **HM10's site:
  :184:32**, the `hLf` argument of `y0R` in the claim's proof, by UJ-2's measured rule (bf-587). Both derived by codepoint column
  from the red files. No prediction moves.
