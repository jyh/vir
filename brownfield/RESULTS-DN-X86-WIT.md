# RESULTS-DN-X86-WIT — STATUS-vir row 855, step B: musl's two x86 statements applied at one instance, every premise closed but the run

Scored 2026-12-07 by the 218th vir head against PREDICTIONS-DN-X86-WIT as pinned (7c9ed1bb). Three logs of record, bf-985
(green), bf-986 and bf-987 (reds), after two declared probes (bf-983 red by a generator slip, bf-984 green). **All seven
predictions HOLD.** **ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within
its length.

## Verdict
- **Both musl x86 statements apply at one instance with every named premise closed** (Brownfield/S2B/X86WitDn.lean, namespace
  `Brownfield.S2BDn`). The instance is S1b's D4 CONTENTS at placed addresses, `eTyDn 11 4 2`:
  - the store is two regions: base, 11 bytes `[3, 192, 5, 1, 1, 128, 0, 5, 192, 5, 5]` at 0x0C000000; dest, 2 cells of 170 at
    0x0D000000;
  - DnClaim's B1, SpaceOK, MsgLen and Bytes hold there by `decide`;
  - the layout is W's (X86WitUw), with env0 moved so the four argument words end at envTop;
  - the machine writes the 12 nonzero live cells and the four words `[scaleLay dest, 2, scaleLay base, 11]`.
  - `dn_x86j_value_d4` and `dn_x86j_out_d4` apply X1 and X2 with CodeDn's code facts. Only the source run
    (`Steps₂ … (.ret a, σ')`, `Atom.eval a = some w`) stays a hypothesis in each.
- **No new lemma.** W's generic `region_setW` is imported; StoreUnion gives the rest.
- **The two reds show both premises are load-bearing.** One word too high for env0 fails driverCallDn's `hi` (the words end past
  envTop). SpaceOK claimed at space 3 against dest's 2 cells fails its own `decide`, and each application, which passes it at
  the instance's space, then mismatches.
- The kernel decides it in seconds: X86WitDn built in 5.6 s; bf-984's probe took 12 s by `date`.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| B1 | bf-985 `Brownfield.S2B.X86WitDn`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; 0 lines naming `(deterministic) timeout` or `maxHeartbeats`; `Built Brownfield.S2B.X86WitDn (5.6s)` | **HOLDS** |
| B2 | bf-985's own axiom lines (X86WitDn.lean:264–269, `S2BDn` in each), exactly six: `wfDn`, `layDn_ok`, `driverCallDn`, `dn_x86j_value_d4`, `dn_x86j_out_d4` on `[propext, Classical.choice, Quot.sound]`; `bytesPreDn` on `[propext, Quot.sound]` | **HOLDS** |
| B3 | bf-986 `attempts/X86WitDnRedL.lean`, after bf-985: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **230:11**, "Tactic `decide` proved that the proposition …" (driverCallDn's `hi`). No abort | **HOLDS** |
| B4 | bf-987 `attempts/X86WitDnRedS.lean`, after bf-985: `saltbuild EXIT=1`; THREE errors (`:L:C:` 3, `^error` 0) at **66:34** ("Tactic `decide` proved …", `SpaceOK 2 3`), **248:61** and **255:59** ("Application type mismatch", `hSpDn` in each application). No abort | **HOLDS** |
| B5 | `git diff --name-only --diff-filter=MDR 7c9ed1bb^..7c9ed1bb`: 0 files (control: `--diff-filter=A` lists 11 added files); the working tree modifies none since | **HOLDS** |
| B6 | 5 logs for step B: bf-983, bf-984, bf-985, bf-986, bf-987. The price said 3–5 | **HOLDS** (at the top: one log was the slip) |
| B7 | A fresh regeneration into scratch, `--probe` then `--promote logs/bf-984.log`: 4 of 4 `cmp` 0 | **HOLDS** |

The counts are re-derivable from the logs: `grep -cE ':[0-9]+:[0-9]+: error'`, `grep -cE '^error: .*:[0-9]+:[0-9]+:'` and
`grep -c sorry` on each, beside its `saltbuild EXIT=` line. None of the five logs carries a home-directory path.

## The slip (bf-983, disclosed where it is scored)
The generator first wrote the four argument words unparenthesized, `writeN layDn.env0 scaleLay aDd 8`, so `scaleLay` itself was
the value argument: 10 errors, the first at 192:25, the other nine `decide`s over that memory. W's text parenthesizes each
word. One token fixed; bf-984 was green. The cost was one log, inside the price.

## Limits
- ilen15 is x86lean's coarse length model, as in every witness here.
- **Both statements are still OPEN.** Step R supplies the run: one `endB (run₂ N cfg) = true` by `decide +kernel` at fuel about
  650 (step M counted 575). Then G regenerates the hardened headline list and grounds both.
- bf-985 carries three warnings from X86WitDn.lean: the two `def`s' "is a proposition; use `theorem`" (246:0, 253:0, as
  X86WitUw's carry), and "This simp argument is unused" at 225:25 (the `words` arm for index 0, W's text spliced unchanged).

## ADDENDUM 1 (row 879, 238th head): the headers formatted
The four files scored above shipped with seven unformatted `%(…)` placeholders on header lines 3–5. In the generator, `%`
bound to the body literal only. Row 879 fixed the generator, regenerated the four (comment lines 2–5 only), and re-ran the
probe, the library and both reds: bf-1063 … bf-1066, every result above reproduced (RESULTS-DN-X86-WIT-HEADER, 6 of 7 HOLD;
its H2 is a prediction about lake's rebuild set). The byte receipts above describe the row-855 bytes, at their pins.
