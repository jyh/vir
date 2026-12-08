# E-C4 (2), the other six members restated TIED — results

Predictions: s3/EC4-TIED6-PREDICTIONS.md, committed alone at de170a89 (branch row902, on jyh/vir#134's head 82e5aedf), before
any file below existed. Every build went through the campaign's logged wrapper and is judged by its `saltbuild EXIT=` line; error
counts are taken in both orders (`file:l:c: error` and `error: file:l:c`).

## Scored
| | predicted | measured | |
|---|---|---|---|
| P1 | three token-map controls reproduce the originals' instantiations; the generator refuses otherwise | s3/tools/mk_tiedproved.py: MAP over `compile_x86_provedS`'s conclusion = `compile_entry_run`'s inner clauses, tail `))`; k7/tools/mk_routertiedproved.py: MAP_B1 over `compile_x86_proved`'s clause (1) = `router_triple_x86_proved_p`'s machine conjunct, MAP_B2 over `compile_entry_run`'s conclusion = `router_entry`'s (whitespace flattened). Two more controls in mk_tiedproved.py: `compile_x86`'s clauses (1) and (3) = `compile_x86_proved`'s conclusion, and provedS's = proved's. Generator mutants: an unmapped `s` and a kept clause (2) (s3); MAP_B1 without `m` and MAP_B2 with `L.reRet` unqualified (k7); each refuses at its control | HOLD |
| P2 | TiedProved, TiedNoArith EXIT=0 in ≤ 2 builds each, 0 errors, 4 axiom lines standard; proofs name nothing beyond the originals, Tied3 and the listed lemmas | each EXIT=0 at its FIRST build (row902-tiedproved-001, row902-tiednoarith-001), 0/0 errors, 4 own axiom lines `[propext, Classical.choice, Quot.sound]`. Beyond its original's proof and Tied3's two proofs, each proof names nothing, except A4, which names `compile_x86_provedS_tied` (by script over the identifiers) | HOLD |
| P3 | TiedProvedK at the 859bce8 pin with only counted replacements, EXIT=0, 3 axiom lines; RouterTiedProved EXIT=0 in ≤ 2, 2 axiom lines, nothing beyond the K7 copies | TiedProvedK: 6 replacements, each once, 161 body lines byte-identical (k7/tools/mk_tiedprovedk.py, derived from mk_tiedk.py; mutants on the blob and on an unmatched replacement refuse); EXIT=0 at its first build. RouterTiedProved EXIT=0 at its first build; B1 names beyond its original only `K7.compile_x86_proved_tied`, B2 only `K7.compile_entry_run_tied`. 5 axiom lines, all standard | HOLD |
| P4 | A3's witness, MAIN side at refuter D's configuration, EXIT=0 in ≤ 2 | s3/probes/TiedNoArithWit.lean (by s3/tools/mk_tiednoarithwit.py): `D.w5nat_main` lands on the DONE disjunct with `MemRel lay0 (run₂ 5 (Pc, σ0)).2 m'`; RES refuted by `resWhy_false`. EXIT=0 at its first build (row902-tiednoarithwit-001) | HOLD |
| P5 | B1's witness, MAIN side at RouterWitP's zero world, unchecked, EXIT=0 in ≤ 3 with the probe | the probe (row902-witprobe-001) printed one unstopped return at N = 62, stopped at 63; `K7.RWPT.wTP_main` (k7/probes/RouterTiedProvedWit.lean, by k7/tools/mk_routertiedprovedwit.py --main) lands on DONE with the memory related at σ1, OVF refuted by running the machine over PR, RES by `resWhy_false`. EXIT=0 at its first build (row902-wit-001); 2 builds in all | HOLD |
| P6 | B2 at the floor: `router_entry_tied` applied with every premise discharged | `K7.KW.wW7T` (k7/probes/RouterEntryTiedWit.lean: RouterEntryWit verbatim + wW7's argument text) EXIT=0 at its first build (row902-entrywit-001). The MAIN side was not attempted, as predicted | HOLD |
| P7 | each red EXIT=1 with errors only at the moved theorem and its appliers; sites pinned before the build | s3 (pinned in 5d0a2509): EXIT=1, exactly 1 error, at :59 (row902-tiednoarithred-001). k7 (pinned in 160ae662): EXIT=1, exactly 2 errors, at :61 and :232, none at A2's identical line :108 (row902-red-001) | HOLD |
| P8 | 9 to 14 logged builds | 10: 4 in s3, 6 in k7 | HOLD |

**8 of 8 HOLD.**

## What this establishes
All nine statements that E-C4 names now have a tied restatement beside them. This branch adds six; jyh/vir#134 added the router's
three. In each, clause (1)'s DONE side is reached by the word run, and its final word memory is related to the final source store.
An OVF disjunct, where one remains, is a reached word state. The witnesses come in two depths:
- **MAIN side** (a closed configuration that lands on DONE with the memory relation): A3 (`D.w5nat_main`), B1 (`K7.RWPT.wTP_main`),
  and A1 through B1, which applies A1's K7 copy.
- **Floor** (applied with every premise discharged): B2 (`K7.KW.wW7T`), and through it A4's and A2's K7 copies.

A1, A2 and A4 in s3 are witnessed only through their K7 copies (the LIMIT the predictions stated). Those copies are byte-identical
apart from the counted lines.

## Not done here
E-C4's item (3), the census of the public prose copies, is not done here. No verdict is re-scored.
