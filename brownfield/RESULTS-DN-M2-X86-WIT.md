# RESULTS-DN-M2-X86-WIT — STATUS-vir row 876, step B: M2's two x86 statements at one instance, every premise closed but the run

Scored 2026-12-07 by the 235th vir head against PREDICTIONS-DN-M2-X86-WIT as pinned (f89ef863). Three logs of record, bf-1044
(green), bf-1045 and bf-1046 (reds), after one declared probe (bf-1043, green at its first build). **All seven predictions
HOLD.** **ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within its length.

## Verdict
- **Both M2 x86 statements apply at one instance with every named premise closed** (Brownfield/S2B/X86WitDnM2.lean, namespace
  `Brownfield.S2BDnM2`). The instance is S1b's D4 CONTENTS at v1.1.2's placed addresses, `eTyDnM2 11 4 2`:
  - the store is two regions: base, 11 bytes `[3, 192, 5, 1, 1, 128, 0, 5, 192, 5, 5]` at 0x0C000000; dest, 2 cells of 170 at
    0x0D000000;
  - DnClaim's B1, SpaceOK, MsgLen and Bytes hold there by `decide`;
  - **M2's spec at the instance:** at walkM2_ends' fuel `dnBoundM2 4 2` it returns `rDnM2`, read off the spec itself
    (`hSpecDnM2`, `decide +kernel`). Its output is DnSpecM2.lean's census line for the instance, `some (3, [128, 0])` (case 103:
    P092, `censusDnM2`, at the witness's own message);
  - the layout is v1.1.2's (W's, env0 moved so the four argument words end at envTop); the machine writes the 12 nonzero live
    cells and the four words `[scaleLay dest, 2, scaleLay base, 11]`.
  - `dnM2_x86j_value_d4` and `dnM2_x86j_out_d4` apply X1 and X2 with CodeDnM2's code facts. Only the source run
    (`Steps₂ … (.ret a, σ')`, `Atom.eval a = some w`) stays a hypothesis in each.
- **The two reds show both premises are load-bearing.** One word too high for env0 fails driverCallDnM2's `hi`. SpaceOK claimed
  at space 3 against dest's 2 cells fails its own `decide`, and each application, which passes it at the instance's space,
  then mismatches; the spec's facts are untouched by it.
- The kernel decides it in seconds: X86WitDnM2 built in 6.5 s (v1.1.2's 5.6 s).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| MB1 | bf-1044 `Brownfield.S2B.X86WitDnM2`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; 0 `:L:C: error` lines naming heartbeats or a timeout; `Built Brownfield.S2B.X86WitDnM2 (6.5s)` | **HOLDS** |
| MB2 | bf-1044's own axiom lines (`S2BDnM2` in each), exactly eight: `wfDnM2`, `layDnM2_ok`, `driverCallDnM2`, `dnM2_x86j_value_d4`, `dnM2_x86j_out_d4` on `[propext, Classical.choice, Quot.sound]`; `bytesPreDnM2` on `[propext, Quot.sound]`; `hSpecDnM2`, `censusDnM2` on `[propext]` | **HOLDS** |
| MB3 | bf-1045 `attempts/X86WitDnM2RedL.lean`, after bf-1044: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **242:11**, "Tactic `decide` proved that the proposition …" (driverCallDnM2's `hi`). No abort | **HOLDS** |
| MB4 | bf-1046 `attempts/X86WitDnM2RedS.lean`, after bf-1044: `saltbuild EXIT=1`; THREE errors (`:L:C:` 3, `^error` 0) at **67:36** ("Tactic `decide` proved …", `SpaceOK 2 3`), **260:91** and **268:89** ("Application type mismatch", `hSpDnM2` in each application). No abort | **HOLDS** |
| MB5 | `git diff --name-only --diff-filter=MDR f89ef863^..HEAD`: 0 files (control: `--diff-filter=A` lists the pin's 7 added files), measured before this file's commit | **HOLDS** |
| MB6 | 4 logs for step B: bf-1043 (the probe), bf-1044, bf-1045, bf-1046 (v1.1.2's: 5, one a slip) | **HOLDS** |
| MB7 | A fresh regeneration into scratch, `--probe` then `--promote logs/bf-1043.log`: 4 of 4 `cmp` 0 | **HOLDS** |

None of the four logs carries a home-directory path.

## Found on the way (record)
- v1.1.2's Brownfield/S2B/X86WitDn.lean header carries the literal `%(LB)d` … placeholders (mk_wit_dn.py formats only its
  template's last literal). A comment-only defect; that file is not edited. M2's header is formatted.
- The port's own capture slip (a local `out` rebinding the output path) wrote one untracked file before the pin; it was read
  and deleted, and the generator now refuses a non-`.lean` output path (a seat card, its third instance).

## Limits
The source run stays a hypothesis here: step R (the run in the kernel at this store) closes it, then G (the headline list).
