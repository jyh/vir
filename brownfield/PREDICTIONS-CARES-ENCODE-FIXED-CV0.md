# STATUS-vir row 722 stage 0a: c-ares 1.12.0's encoder's cap-var term — predictions, pinned BEFORE T is run and before any build

Written 2026-12-04 by the 170th vir head on local branch `brownfield-layer`. Row 722's third function, in PRICE-CARES-ITEM5-X86's
order: `cares_encode_fixed` (1.12.0's FIXED writer; object-CARES/cares_encode_fixed.c), whose L2 safety and value are row 709's
(GreenCaresSafe `cares_fixed_safe`, GreenCaresVT `cares_fixed_value_tight`, namespace Brownfield.CS). Template: this row's stage 0a
for cares_count (PREDICTIONS-CARES-COUNT-CV0, 4/4 HOLD; CaresCountCvProbe). The price's re-price gate falls after this function's
stage 3, not here.

## What is run
- T, unchanged at this head, with the count's flags: `python3 -I tools/llvm2s1.py object-CARES/cares_encode_fixed.O0.ll --layer
  --no-default --movechk --cap-var --lean <ABSOLUTE path> --name tl_cares_encode_fixed_mcv`.
- **`Brownfield/CaresEncodeFixedCvProbe.lean`**: CaresCountCvProbe.lean with names changed (namespace Brownfield.FV,
  `eFv := raiseT tl_cares_encode_fixed_mcv`), no arguments to apply, and the wfB level 2 (control 1) for two caps.

## Derived before the pin (from the committed L2 term TL_cares_encode_fixed_mc.lean, GreenCaresSafe, the IR and T's source)
- The IR defines `i32 @cares_encode_fixed(ptr noundef %q0, ptr noundef %name)`: TWO arguments, both pointers.
  GreenCaresSafe:22 tests 32 blocks of the L2 term's dispatcher, so T's count with the default is 33 (the price table's 33).
- The L2 term has 78 `.letOp` (49 `.m`, 23 `.load`, 6 `.store`), 0 `.letE` and 2 `.const (.cap` (needles over the file). The
  cap-var rule (measured on p1 46 → 46 letOp and 0 → 22 letE; size 0 → 1; count 0 → 7): the letOps stay and each memory op gains
  one letE, so 23 + 6 = **29**.
- **Γ₀'s order:** T makes Γ₀ the caps in REVERSE first-seen order (llvm2s1.py:995–996). The L2 term's first cap is `ARG_q0`, its
  second `ARG_name`, so Γ₀ = **[CAP_name, CAP_q0]**. Control on the axis: p1's L2 term sees `ARG_user_args` before `ARG_from`, and
  T's committed p1 term reads Γ₀ = [CAP_from, CAP_user_args].
- `TL_cares_encode_fixed_mcv`, `CaresEncodeFixedCvProbe` and `namespace Brownfield.FV` occur nowhere in Brownfield/.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| FC1 | T rc 0. The ACCEPTED line names fn=cares_encode_fixed, **33 blocks**. The term has **NO parameters** (`def tl_cares_encode_fixed_mcv  : Code`): both pointers are Γ₀ variables. Its CAP-VAR header reads **Γ₀ = [CAP_name, CAP_q0]**. It has **78 `.letOp` (49 `.m`, 23 `.load`, 6 `.store`) and 29 `.letE`**, one per memory op, and 0 `.const (.cap`. | T's stdout; the needles over the file | any count differs, or the order |
| FC2 | **CaresEncodeFixedCvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders): `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` decide `true` on `eFv`, and the control `Tm.wfB 1` decides `false` (one cap short). Each is on `[propext]` or fewer. | the bf log | a red, or an axiom beyond propext |
| FC3 | The probe is CaresCountCvProbe.lean with names changed: `diff` shows only the header docstring, the import, the namespace pair, `eFv`'s definition, the four theorems (names and the wfB levels) and their four `#print` lines. **≤ 30 lines.** | `diff`; `wc -l` | any other change |
| FC4 | The term and the probe each build in under 60 s. | the log | over 60 s |

Build: `PRIO=P2 ./logged-build.sh bf-432 Brownfield.CaresEncodeFixedCvProbe` on committed sources (the emission and the probe are
committed before it). Next, stage 0b: the CV port of the L2 safety and value files, predictions pinned first.
