# STATUS-vir row 722 stage 0a: c-ares 1.11.0's count function's cap-var term — predictions, pinned BEFORE T is run and before any build

Written 2026-12-04 by the 169th vir head on local branch `brownfield-layer`. Row 722's second function, in PRICE-CARES-ITEM5-X86's
order: `cares_count` (1.11.0's VULNERABLE size computation, CVE-2016-5180; object-CARES/cares_count.c), whose L2 value is row 709's
(GreenCaresCountV, namespace Brownfield.CK). Template: this row's own stage 0a for cares_size_fixed (PREDICTIONS-CARES-SIZE-CV0,
4/4 HOLD; CaresSizeCvProbe).

## What is run
- T, unchanged at this head, with cares_size_fixed's flags: `python3 -I tools/llvm2s1.py object-CARES/cares_count.O0.ll --layer
  --no-default --movechk --cap-var --lean <ABSOLUTE path> --name tl_cares_count_mcv`.
- **`Brownfield/CaresCountCvProbe.lean`**: CaresSizeCvProbe.lean with names changed (namespace Brownfield.KV,
  `eKv := raiseT tl_cares_count_mcv`), no arguments to apply.

## Derived before the pin (from the committed L2 term TL_cares_count_mc.lean, GreenCaresCountV and the IR)
- The IR defines `i32 @cares_count(ptr noundef %name)`: ONE argument, a pointer. GreenCaresCountV:26 tests 10 blocks of the L2
  term's dispatcher, so T's count with the default is 11 (the price table's 11).
- The L2 term has 23 `.letOp` (16 `.m`, 7 `.load`, 0 `.store`), 0 `.letE` and 1 `.const (.cap` (needles over the file). The
  cap-var rule measured on p1 (46 → 46 letOp, 0 → 22 letE) and on cares_size_fixed (6 → 6, 0 → 1): the letOps stay and each memory
  op gains one letE.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| KC1 | T rc 0. The ACCEPTED line names fn=cares_count, **11 blocks**. The term has **NO parameters** (`def tl_cares_count_mcv  : Code`): name's pointer is the one Γ₀ variable. Its CAP-VAR header reads **Γ₀ = [CAP_name]**. It has **23 `.letOp` (16 `.m`, 7 `.load`, 0 `.store`) and 7 `.letE`**, one per load, and 0 `.const (.cap`. | T's stdout; the needles over the file | any count differs |
| KC2 | **CaresCountCvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders): `Tm.wfB 1`, `Tm.fnOk` and `Tm.ok2` decide `true` on `eKv`, and the control `Tm.wfB 0` decides `false`. Each is on `[propext]` or fewer. | the bf log | a red, or an axiom beyond propext |
| KC3 | The probe is CaresSizeCvProbe.lean with names changed: `diff` shows only the header docstring, the import, the namespace pair, `eKv`'s definition and the four theorem names in their checks and `#print` lines. **≤ 30 lines.** | `diff`; `wc -l` | any other change |
| KC4 | The term and the probe each build in under 60 s. | the log | over 60 s |

Build: `PRIO=P2 ./logged-build.sh bf-422 Brownfield.CaresCountCvProbe` on committed sources (the emission and the probe are committed
before it). Next, stage 0b: the CV port of GreenCaresCountV by tools/cv_port.py, predictions pinned first.
