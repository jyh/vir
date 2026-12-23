# PREDICTIONS-DN-M2-X86-WIT — STATUS-vir row 876, step B: M2's two x86 statements at one instance, every premise closed but the run (pinned before the builds)

Written 2026-12-07 by the 235th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-1044, bf-1045 and bf-1046**, after
one declared probe, bf-1043 (not of record; green at its first build; `--promote` reads only its EXIT line). The step is
PRICE-MUSL-M2-X86's "M C B R G" step B, in v1.1.2's form (RESULTS-DN-X86-WIT: 7 of 7). **ASSUMED (B1, T's ONE-REGION rule):
end and src are offsets into base's region within its length.**

## 1. Read before the pin
- **The instance is D4's contents at v1.1.2's placed addresses** (GreenDnJ's `msgD4`/`destD4`/`endD4`/`srcD4`/`spaceD4`, read,
  never typed): base 11 bytes (10 nonzero) at 0x0C000000, dest 2 cells of 170 at 0x0D000000, `eTyDnM2 11 4 2`, with CodeDnM2's
  facts (RESULTS-DN-M2-X86-CODE).
- **What M2 adds to v1.1.2's witness, all in the generator:** M2's x86 theorems take the fuel and the spec's result (RESULTS-DN-
  M2-X86-X12), so the witness passes `DNS.dnBoundM2 4 2` (walkM2_ends' fuel), `rDnM2` (the result read off the spec at the
  witness's message, `getD`) and `hSpecDnM2` (that the spec returns `some rDnM2` there, by `decide +kernel`). `censusDnM2` ties
  the instance to DnSpecM2.lean's census line for it (case 103: P092; its right side `some (3, [128, 0])` read by the generator's
  `census()`), at the witness's own message `msgOf aBd fBd 11`.
- **bf-1043, the probe** (`--probe attempts/WitDnM2Probe.lean`): `saltbuild EXIT=0`, 0 errors, 0 `sorry`; 8 axiom lines: `wfDnM2`,
  `layDnM2_ok`, `driverCallDnM2`, `dnM2_x86j_value_d4`, `dnM2_x86j_out_d4` on all three; `bytesPreDnM2` on `[propext, Quot.sound]`;
  `hSpecDnM2` and `censusDnM2` on `[propext]`.
- **Two generator slips caught before the pin, neither in a built file:** (1) the census reader's result bound to a local named
  `out`, the probe's output-path parameter, so the first dry run wrote the probe to a file named `some (3, [128, 0])` in the tree
  (untracked; inspected, then deleted); the locals are now `ccase`/`cout`, and the generator REFUSES a non-`.lean` output path.
  (2) An empty heredoc to python3, refused by the interp-feed guard; nothing ran.
- **A record defect in v1.1.2's file, found here and not edited:** Brownfield/S2B/X86WitDn.lean's header carries the literal
  `%(LB)d`… placeholders (mk_wit_dn.py formats only the template's last literal: `%` binds tighter than `+`). M2's generator
  formats its header.

## 2. The objects
- `tools/mk_wit_dn_m2.py` (new): tools/mk_wit_dn.py by an exact ordered token rename (11 rules, each matched; `Dn` → `DnM2`
  with GreenDnJ and DnClaim protected) and the hand edits above.
- `attempts/WitDnM2Probe.lean` (GENERATED `--probe`; bf-1043).
- `Brownfield/S2B/X86WitDnM2.lean` (GENERATED `--promote logs/bf-1043.log`): the probe's text, its header line changed (`diff`: 1
  line), namespace `Brownfield.S2BDnM2`.
- `attempts/X86WitDnM2RedL.lean` (env0 one word higher; RED-SITE 242:11) and `attempts/X86WitDnM2RedS.lean` (`SpaceOK 2 3`;
  RED-SITEs 67:36, 260:91, 268:89), each ONE code line changed, sites printed by the generator from the files' bytes.

## 3. Predictions
| id | prediction |
|---|---|
| MB1 | bf-1044 `Brownfield.S2B.X86WitDnM2`: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; 0 `:L:C: error` lines naming heartbeats or a timeout. |
| MB2 | bf-1044's own axiom lines (`S2BDnM2` in each), exactly eight: `wfDnM2`, `layDnM2_ok`, `driverCallDnM2`, `dnM2_x86j_value_d4`, `dnM2_x86j_out_d4` on `[propext, Classical.choice, Quot.sound]`; `bytesPreDnM2` on `[propext, Quot.sound]`; `hSpecDnM2`, `censusDnM2` on `[propext]`. |
| MB3 | bf-1045 `attempts/X86WitDnM2RedL.lean`, after bf-1044: `saltbuild EXIT=1`; exactly ONE error in both orders, at **242:11**, "Tactic `decide` proved that the proposition …" (driverCallDnM2's `hi`). No abort. |
| MB4 | bf-1046 `attempts/X86WitDnM2RedS.lean`, after bf-1044: `saltbuild EXIT=1`; exactly THREE errors in both orders, at **67:36** ("Tactic `decide` proved …", `SpaceOK 2 3`), **260:91** and **268:89** ("Application type mismatch", `hSpDnM2` in each application). No abort. |
| MB5 | `git diff --name-only --diff-filter=MDR <pin>^..HEAD` at scoring: 0 files. |
| MB6 | 4 logs for step B: bf-1043 (the probe), bf-1044, bf-1045, bf-1046 (v1.1.2's: 5, one a slip). |
| MB7 | A fresh regeneration into scratch, `--probe` then `--promote logs/bf-1043.log`: 4 of 4 `cmp` 0. |

## What would show it wrong
- The green red at `hSpecDnM2` or `censusDnM2` (the kernel not reducing `msgOf` over the `updW` chain) or at an application's
  new arguments (the fuel/result/hSpec positions).
- RED S showing a fourth error at `hSpecDnM2`: SpaceOK's change reached the spec's facts (it must not; they do not mention dest).
