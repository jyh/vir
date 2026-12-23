# RESULTS-DN-X86-WIT-HEADER — STATUS-vir row 879: the D4 witness headers, formatted

Scored 2026-12-07 by the 238th vir head against PREDICTIONS-DN-X86-WIT-HEADER as pinned (85546d5c), by
`python3 -I tools/score_wit_dn_header.py 85546d5c`. Four logs: bf-1063 (the probe's audit), bf-1064 (X86WitDn and its four
library importers), bf-1065 and bf-1066 (the reds). **Six of seven HOLD. H2 is FALSE as written, and the error is mine:** I
predicted that lake would rebuild all five modules. It rebuilt only X86WitDn.

## Verdict
The four files now carry formatted headers: base 11 bytes at 0x0C000000, 10 nonzero; dest 2 cells of 170 at 0x0D000000;
`eTyDn 11 4 2`. Their Lean text below the header is byte-identical to the pin's (H6). Every result recorded at row 855
reproduces: the probe is green with the same six axiom rows, and each red fails at the same sites. The generator now refuses a
surviving placeholder.

## The predictions, scored
| id | reading | verdict |
|---|---|---|
| H1 | bf-1063 `attempts/WitDnProbe.lean` (audit): `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; six bare axiom rows, equal to bf-984's | **HOLDS** |
| H2 | bf-1064: `saltbuild EXIT=0`; 0 errors; 0 `sorry`; **`Built` 1 of 5** (X86WitDn, 5.4 s). X86WitDnRun, X86WitDnMain and X86VersionsDnM2Wit read `Replayed`, and X86WitDnGround (no messages) prints no line, at job 1088 of 1090. Each module's axiom rows equal its log of record: X86WitDn 6 = bf-985, Run 3 = bf-989, Ground 0 = bf-991, Main 3 = bf-993, VersionsDnM2Wit 3 = bf-1061 | **FALSE as written** (see below) |
| H3 | bf-1065 `attempts/X86WitDnRedL.lean`: `saltbuild EXIT=1`; sites [230:11], bf-986's [230:11]; no other error; no abort | **HOLDS** |
| H4 | bf-1066 `attempts/X86WitDnRedS.lean`: `saltbuild EXIT=1`; sites [66:34, 248:61, 255:59], bf-987's the same; no other error; no abort | **HOLDS** |
| H5 | Placeholders at HEAD: 0, 0, 0, 0. At the pin: 7, 7, 7, 7. Brownfield `.lean` files carrying one at HEAD: 0 | **HOLDS** |
| H6 | Lines changed against the pin's bytes: WitDnProbe [3, 4, 5]; X86WitDn, RedL and RedS [2, 3, 4, 5] | **HOLDS** |
| H7 | 3 of 3 promoted files read "green at bf-1063;" | **HOLDS** |

## H2, FALSE as written
- **Measured:** lake rebuilt X86WitDn itself and none of its importers. Their stored messages were replayed, and every axiom
  row equals the row in the log that last built that module.
- **Not measured (a reading):** lake's `.trace` files record output hashes (X86WitDn's olean is `8bc63e51c531c135`). A
  replay of every importer fits a dependent trace keyed on its imports' output hashes, so the comment changed no compiled
  output. The old hash was overwritten, so the olean itself was not compared.
- **What the prediction should have said:** X86WitDn is `Built`, and each importer is either `Built` or up to date, with its
  axiom rows equal to its log of record. That reading holds. The prediction is scored as pinned.

## The generator
- `tools/mk_wit_dn.py`: the header literal is formatted with its own `% dict(…)`. `--probe` refuses any surviving
  `%(NAME)d` or `%(NAME)s`.
- Backward mutant, run before the pin: with the header's `% dict(…)` removed and the guard kept, the generator exits 2 and
  writes nothing.
- Regeneration: `--probe` (printout `logs/mk-wit-dn-probe-r879.out`) wrote the tree's probe, which is byte-equal to an earlier
  scratch run. `--promote logs/bf-1063.log` into scratch (printout `logs/mk-wit-dn-r879.out`, whose four RED-SITE lines equal
  the sites H3 and H4 read). The three files were copied into the tree and `cmp` read 0 against scratch.

## Limits
- The six `attempts/` files that import X86WitDn (other rows' audits) were not re-run. bf-1064 shows X86WitDn's importers
  replaying, but those audits are not of record here.
- None of the four logs carries a home-directory path.
