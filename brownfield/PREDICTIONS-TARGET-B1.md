# STATUS-vir row 521, step 1: can the kernel evaluate the code-size premises? — predictions, pinned BEFORE the probe

Written 2026-12-01 by the 113th vir head on local branch `brownfield-layer`, per PRICE-TARGET-SIDE.md's default (measure the one
unmeasured line first). **When this file is committed, no probe of it exists.** The writer is also the builder.

## The probe (attempts/HbProbe.lean, not part of the library)
One concrete instance of u32_add's lowering: a = 5, `ilen = fun _ => 15` (a padded encoding), base = 0x400000, with C and P chosen
as `S3.ctxOfU` and `S3.lower3u` of `lower2T [] (eU 5) []`. It contains:
- a FALSE bound `S3.bytes C (S3.allCode C tbl main) < 16` by `decide`. This is the red, and it can only be refuted if the kernel
  computed the byte count;
- the TRUE bound `< 2 ^ 64` by `decide`;
- `#reduce` of the byte count and of `S3.needW main`, so the log carries the values.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| TC1 | In one build, `decide` proves the `< 16` bound FALSE (exactly one error, that one), and the `< 2 ^ 64` bound closes. | the bf log, errors counted in both orders | the bound is not decided either way, any other error, or the build times out | blind |
| TC2 | `#reduce` prints a numeral for the byte count and for `needW main`, and `needW main ≤ 16`. | the bf log | either does not reduce to a numeral, or needW > 16 | blind |
| TC3 | The probe takes ≤ 2 bf builds. | `saltbuild EXIT=` lines | > 2 | blind |

**What would show this file wrong:** a row edited after the probe file is committed.
