# RESULTS-DN-M2-X86-X12 — STATUS-vir row 875, stages X1 and X2: M2's `__dn_expand` at x86, its VALUE and its OUTPUT

Scored 2026-12-07 by the 235th vir head against PREDICTIONS-DN-M2-X86-X12 as pinned (310f5217). Four logs of record: bf-1036 and
bf-1038 green, bf-1037 and bf-1039 red; no probe. **All seven predictions HOLD.**

**ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within its length.

## Verdict
- **`dnM2_x86j_value`** (S2B/X86DnM2.lean). Take the agent-written musl fix M2's `__dn_expand` hardened term, as the typed
  instance S2B compiles. Take any fuel n at which M2's spec returns r, and any terminating source run. At some x86 step count,
  that run is matched in one of two ways. Either a resource exit, or an x86 state R3-related to a word run that ends `done` with
  words VRel-related to `bits 32` of `r.1`.
- **`dnM2_x86j_out`** (S2B/X86OutDnM2.lean): the same, through `G_mem`. In the done branch, the CPU's 8-byte word at every cell
  of the two regions is what the claim's post states:
  - `dest` holds r's cells over its old contents (`dnPut dest r.2 gd`);
  - `base` is unchanged.
- **The hypotheses** are DnClaimM2H's: B1, SpaceOK, MsgLen, Bytes over the two regions, and the spec's result `hSpec` at fuel n.
  Beside them: the loader's facts and the code-size facts `hbytes`, `hNm`, `hNt`. **No parameter-range premise:** `dnM2_ranges`
  derives `dnM2_ok2`'s three `inRange`s.
- Stage 3's input is row 874's `dnM2_srcInRange_typed`, its two length bounds read off `Placed`.
- These are M2's first x86 theorems. Each took ONE application of G (or G_mem), and each built at its first try.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| MG1 | bf-1036 `Brownfield.S2B.X86DnM2`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`. 3 axiom lines (X86DnM2.lean:95–97): `dnM2_ranges` `[propext, Quot.sound]`; `dnM2_noFaultPV` and `dnM2_x86j_value` each `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| MG2 | bf-1037 `attempts/X86DnM2Red.lean`, after bf-1036: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **44:40**, "Application type mismatch" (the swapped environment) | **HOLDS** |
| MH1 | bf-1038 `Brownfield.S2B.X86OutDnM2`, after bf-1036: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`. `dnM2_x86j_out` `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| MH2 | bf-1039 `attempts/X86OutDnM2Red.lean`, after bf-1038: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **63:57**, "Application type mismatch" at dest's `readback_cell` | **HOLDS** |
| MX3 | 4 logs for row 875: bf-1036 … bf-1039 (the price: 2–5; v1.1.2's actual 5, with a probe) | **HOLDS** |
| MX4 | `git diff --name-only --diff-filter=MDR 310f5217^..HEAD`: 0 files (control: `--diff-filter=A` lists the pin's 6 added files), measured before this file's commit | **HOLDS** |
| MX5 | A fresh regeneration into scratch after the builds: the four files 4 of 4 `cmp` 0, the two RED-SITE lines printed again (44:40, 63:57) | **HOLDS** |

The counts are re-derivable from the logs: `grep -cE ':[0-9]+:[0-9]+: error'`, `grep -cE '^error: .*:[0-9]+:[0-9]+:'` and
`grep -c 'declaration uses'` on each, beside its `saltbuild EXIT=` line. None of the four logs carries a home-directory path.

## What this used
v1.1.2's generator, renamed token for token: its every capture ran against M2's S12 and S3 files unchanged. The one difference
in the statements is M2's S12 form: the value at any fuel n at which the spec returns r, with `r.1` and `r.2` in place of
v1.1.2's `dnSpec … .1` and `.2`. That came in through the binder capture, and no proof text changed.

## Limits
- The x86 statements are conditional on a terminating source run and on the spec's result at a fuel; `dnM2_value_typed_total`
  gives such an r at `dnBoundM2`, and the witness (row 876) exhibits a run at an instance.
- The code-size facts stay hypotheses, as in v1.1.2's form.
