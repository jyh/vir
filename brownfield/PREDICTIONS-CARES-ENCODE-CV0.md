# STATUS-vir row 722 stage 0a: c-ares 1.11.0's VULNERABLE writer's cap-var term — predictions, pinned BEFORE T is run and before any build

Written 2026-12-04 by the 171st vir head on local branch `brownfield-layer`. Row 722's fourth function, in PRICE-CARES-ITEM5-X86's
order as re-priced (ADDENDUM 1, 9d966f1): `cares_encode` (1.11.0's writer; object-CARES/cares_encode.c), whose L2 safety and value
are row 709's (GreenCaresP1 / -P1V1 / -P1V2 / -P1VT, namespace Brownfield.CP; the value is tight only, `cares_p1_value_tight`).
Template: the 1.12.0 writer's stage 0a (PREDICTIONS-CARES-ENCODE-FIXED-CV0, 4/4 HOLD; CaresEncodeFixedCvProbe).

## What is run
- T, unchanged at this head, with the 1.12.0 writer's flags: `python3 -I tools/llvm2s1.py object-CARES/cares_encode.O0.ll --layer
  --no-default --movechk --cap-var --lean <ABSOLUTE path> --name tl_cares_encode_mcv`.
- **`Brownfield/CaresEncodeCvProbe.lean`**, written by **tools/mk_cares_encode_cv0.py** (committed with this pin) from
  CaresEncodeFixedCvProbe.lean by 13 counted replacements (namespace Brownfield.EV, `eEv := raiseT tl_cares_encode_mcv`).
- tools/s2b_stage_census.py gains a fourth c-ares program, `cares_enc` (CaresEnc|Ev, AFTER cares_fix, which claims the 1.12.0
  names first), so this writer's logs are never filed under crc32; its output over bf-196..bf-443 is otherwise unchanged.

## Derived before the pin
- The IR defines `i32 @cares_encode(ptr noundef %q0, ptr noundef %name)`: TWO arguments, both pointers, as 1.12.0's.
- **The committed L2 term TL_cares_encode_mc.lean has 78 `.letOp` (49 `.m`, 23 `.load`, 6 `.store`), 0 `.letE` and 2 `.const
  (.cap`** (needles over the file; the same needles over TL_cares_encode_fixed_mc.lean reproduce the 1.12.0 pin's figures, the
  control). By the cap-var rule each memory op gains one letE: 23 + 6 = **29**.
- **Γ₀'s order:** the L2 term's first cap is `ARG_q0`, its second `ARG_name` (first-seen, by a script over the file); T reverses
  first-seen order (llvm2s1.py:995–996), so Γ₀ = **[CAP_name, CAP_q0]**, as 1.12.0's.
- **The block map** (`tools/block_map.py … --layer --no-default --movechk --cap-var --all-ops`, read at this head): `SUMMARY
  blocks=33 loads=23 stores=6 m=49 not_conditions=6`; against 1.12.0's map, the ONLY differing lines are len's: its width (the
  entry jump's and blocks 0 and 7's `(32, 0)` for `(64, 0)`), block 14's `chk addNsw 32` (1.12.0: `bin add 64`), block 16's `cmp
  slt 32` (`cmp ult 64`) and block 18's `trunc 8 32` (`trunc 8 64`).
- The probe's dry run: 28 lines; `diff` against the 1.12.0 probe changes only the header, the import, the namespace pair, the
  definition and the four theorem names and their `#print` lines. `TL_cares_encode_mcv`, `CaresEncodeCvProbe`,
  `namespace Brownfield.EV` and the probe's names occur nowhere in the tree (`eEv` only inside "ConcreteEveryA").

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| EC1 | T rc 0. The ACCEPTED line names fn=cares_encode, **33 blocks**. **NO parameters** (`def tl_cares_encode_mcv  : Code`). CAP-VAR header **Γ₀ = [CAP_name, CAP_q0]**. **78 `.letOp` (49 `.m`, 23 `.load`, 6 `.store`), 29 `.letE`**, 0 `.const (.cap`. | T's stdout; needles over the file | any count differs, or the order |
| EC2 | **CaresEncodeCvProbe.lean is GREEN within ≤ 2 builds**: `Tm.wfB 2`, `Tm.fnOk`, `Tm.ok2` decide `true` on `eEv`; the control `Tm.wfB 1` decides `false`. Each on `[propext]` or fewer. | the bf log | a red, or an axiom beyond propext |
| EC3 | The probe is the generator's output, cmp-equal to this pin's dry run, ≤ 30 lines. | `cmp`; `wc -l` | any other change |
| EC4 | The term and the probe each build in under 60 s. | the log | over 60 s |
| EC5 | **The two emitted cap-var terms differ ONLY at len:** after replacing the function's name, every line of `diff TL_cares_encode_fixed_mcv.lean TL_cares_encode_mcv.lean` carries `w64`/`w32` or a len op's change (`addNsw`, `.add`, `ult`, `slt`, `trunc`), or the header comment. | the diff, read line by line | any other differing line |

Build: `./logged-build.sh bf-444 Brownfield.CaresEncodeCvProbe` on committed sources (P2, O111; the emission and the probe are
committed before it). Next, stage 0b: the CV port of the four L2 files (GreenCaresP1*), predictions pinned first, the opened-name
census run before that pin.
