# STATUS-vir row 722 stage 0a: c-ares 1.12.0's size function's cap-var term — predictions, pinned BEFORE T is run and before any build

Written 2026-12-04 by the 168th vir head on local branch `brownfield-layer`. Row 722 takes c-ares CVE-2016-5180's four functions
through the B chain, in PRICE-CARES-ITEM5-X86's order; this is its first stage, on the smallest term: `cares_size_fixed` (1.12.0's
`strlen(name) + 2`, D5), whose L2 value is row 709's `cares_size_value` (GreenCaresSizeV, namespace Brownfield.CZ). Templates:
row 588's stage 0a (adler, one cap; PREDICTIONS-ADLER-CV0, AdlerCvProbe) and row 705's (p1; PREDICTIONS-SUDO-P1-CV0).

## What is run
- T, unchanged at this head, with the flags of the L2 term (PREDICTIONS-CARES-REFUTE:8) plus `--cap-var`:
  `python3 -I tools/llvm2s1.py object-CARES/cares_size_fixed.O0.ll --layer --no-default --movechk --cap-var --lean <ABSOLUTE path>
  --name tl_cares_size_fixed_mcv`.
- **`Brownfield/CaresSizeCvProbe.lean`**, AdlerCvProbe.lean's shape (namespace Brownfield.ZV, `eZv := raiseT
  tl_cares_size_fixed_mcv`), with no arguments to apply.

## Derived before the pin (from the committed L2 term TL_cares_size_fixed_mc.lean and the IR)
- The IR defines `i64 @cares_size_fixed`. GreenCaresSizeV:25 tests 3 blocks of the L2 term's dispatcher, so T's count with the
  default is 4. The L2 term's only parameter is `ARG_name`, the name pointer, held as ONE cap constant.
- The L2 term has 6 `.letOp` (5 `.m`, 1 `.load`, 0 `.store`) and 0 `.letE` (needles `.letOp (.m`, `.letOp .load`, `.letOp .store`,
  `.letE`, `.const (.cap` over the file: 5, 1, 0, 0, 1). The same needles read p1's mc → mcv as 46 → 46 letOp with 0 → 22 letE (one
  per memory op): the control for "cap-var keeps the letOps and adds one letE per memory op".

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| CZ1 | T rc 0. The ACCEPTED line names fn=cares_size_fixed, **4 blocks**. The term has **NO parameters** (`def tl_cares_size_fixed_mcv : Code`: name's pointer becomes the Γ₀ variable, and the function has no scalar argument). Its CAP-VAR header reads **Γ₀ = [CAP_name]**. It has **6 `.letOp` (5 `.m`, 1 `.load`), 1 `.letE` and 0 cap constants.** | T's output; the needles over the file | any figure differs |
| CZ2 | **CaresSizeCvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders): `Tm.wfB 1`, `Tm.fnOk` and `Tm.ok2` decide `true` on `eZv`, and the control `Tm.wfB 0` decides `false`. Each is on `[propext]` or fewer. | the bf log | a failure, or another axiom |
| CZ3 | The probe is AdlerCvProbe.lean with names changed and the arguments removed: `diff` shows the docstring, the import, the namespace pair, `eZv`'s definition (no binders, its body's term) and the four theorem names in their checks and `#print` lines. **≤ 30 lines.** | `diff`, `wc -l` | any other line differs |
| CZ4 | The term and the probe each build in under 60 s. | the log | over 60 s |

Build: `PRIO=P2 ./logged-build.sh bf-412 Brownfield.CaresSizeCvProbe` on committed sources (the emission and the probe are committed
before it). Next, stage 0b: the CV port of GreenCaresSizeV by tools/cv_port.py, predictions pinned first.
