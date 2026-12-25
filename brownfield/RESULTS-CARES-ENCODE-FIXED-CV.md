# RESULTS — STATUS-vir row 722 cares_encode_fixed stage 0b: the writer's safety and value ports onto its two-cap term (PREDICTIONS-CARES-ENCODE-FIXED-CV, pinned fdb9231, ADDENDA 1–2 at 1a752f5)

Scored by the 170th vir head on local branch `brownfield-layer`. The order:
1. the pin with the generator, its reds tool and the first engine change (fdb9231, 14:38:58);
2. the four generated files (each cmp-equal to the pre-pin scratch dump) and the two reds, committed before any build (7567c7a);
3. **bf-433: RED**; ADDENDA 1–2 and the second engine change, the two affected files regenerated (1a752f5, 14:42:09);
4. bf-434 (green), bf-435 and bf-436 (the reds).

**The three claims are GREEN at the second build** (bf-434: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`):
`FV.cares_fixed_cv_safe`, `FV.cares_fixed_cv_value` and `FV.cares_fixed_cv_value_tight` (c-ares 1.12.0's writer: memory safety, and
its value in a room of any length and in a TIGHT room) are on `[propext, Classical.choice, Quot.sound]` over the closed cap-var
instance `eFv' q0 name`.

## Scored
| id | measured | verdict |
|---|---|---|
| FV1 | `fv_chain`, the length `example` (32) and `fv_default` (against the source's `dRetC`) close by `rfl`: GreenCaresFixedCv built with 0 errors (bf-433 and its replay at bf-434). | **HOLDS** |
| FV2 | `eFv'_eq` on `[propext]`. | **HOLDS** |
| FV3 | **As pinned: FAILS.** The first build (bf-433) was RED: 10 errors, all in GreenCaresFixedCvV2, `encW` ambiguous between `CS.encW` (opened by name) and `VIRC.encW` (brought by `open VIRC`), at 5 sites. Green needed a SECOND engine change (cv_port's optional `qualify` key) and 26 qualified uses (`encW` → `CS.encW`), so neither "the SAME tactic text" nor "the engine's one change" held. **As amended by ADDENDUM 2** (written after the red, before the regeneration): GREEN at bf-434 with three claims on the three axioms; no library, source, stepper or TL edit; the engine's two named changes each passed every other wrapper's `--check` 18 of 18. | **FAILS as pinned; HOLDS as amended** |
| FV4 | **2 builds to green** (≤ 2: bf-433 red, bf-434 green), 4 with the reds (≤ 4), `ticket P2` each, on committed sources. `--check` 4 of 4 IDENTICAL after the builds (0 hand edits). Build times against 6× each source's last logged build: Cv 4.9 s (≤ 34.2), CvV1 3.9 s (≤ 21.6), both at bf-433; CvV2 2.6 s (≤ 14.4) and CvVT 4.3 s (≤ 22.8), at bf-434. | **HOLDS** |
| FV5 | bf-435 (MutA, the substitution order swapped at :274): `saltbuild EXIT=1`, **TWO errors, both on eFv'_eq**, at **:277:0** ("Not a definitional equality") and **:280:376** ("Type mismatch"); cares_fixed_cv_safe has none (its axioms print). | **HOLDS** |
| FV6 | bf-436 (MutB, :274 and :280): eFv'_eq green; **ONE error, at :292:67** ("Application type mismatch"), the last `rfl` of the claim's jump; 0 in the block lemmas. | **HOLDS** |

**5 of 6 HOLD as pinned; FV3 FAILS as pinned and holds as amended.**

## Warnings (linter, recorded, not silenced)
- GreenCaresFixedCvVT: six "This simp argument is unused" (:52:59, :194:61, :194:84, :210:63, :256:133, :267:114). They are the
  source's carried tactic text.

## Reading
- **The miss is a reach failure, not a proof failure.** The engine opens every non-carried source name by name and keeps
  `open VIRC VIRL1 VIRL2`. A source name that a VIRC module also declares is unambiguous in its own namespace and ambiguous in the
  port. The census over the four outputs' 35 opened names found exactly one such name. The count and size ports had none; the
  writer imports `VIRC.encW` through the probe's chain. A future port can run the same census (every opened name against every
  declaration under compiler/, l1/, l2/, s3/; the script was scratch, so the method is the record) BEFORE its pin.
- The first engine change (a column-0 `termination_by`/`decreasing_by` continues its item) was red first: HEAD's engine refused
  this port.

**Next:** stage 1 (TypedFv: the typing derivation for the two-cap term), pinned first.
