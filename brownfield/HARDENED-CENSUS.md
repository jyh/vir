# HARDENED-CENSUS — which plain x86 headlines have no hardened twin, and why (STATUS-vir row 752)

Written 2026-12-05 by the 180th vir head on local branch `brownfield-layer` (at 7bb719d; no Lean). The populations are the two
lists as committed: HEADLINES-BROWNFIELD-X86.tsv (32 plain headlines) and HEADLINES-BROWNFIELD-X86-HARDENED.tsv (16, regenerated
at be8624d). A twin is the plain name with `_x86` read as `_x86j`. Every reason below was checked against an artifact by a scratch
script with a control that fires; none is recalled.

## 1. Sixteen plain headlines have a hardened twin
`adler_x86`, `cares_count_x86_value`, `cares_fixed_x86_value`, `cares_p1_x86_value`, `cares_p1_x86_value_tight`,
`cares_size_x86_value`, `cares_versions_x86`, `crc32_x86`, `strlcpy_x86`, `sumcopy_x86`, `unesc_item5_x86`, `unesc_m2_x86`,
`unesc_m2_x86_value`, `unesc_p1_x86_value`, `unesc_x86`, `unesc_x86_vT`: each has its `…_x86j` twin, all 16 GROUNDED
(RESULTS-HARDENED-CJ-3 HH4). These are every C program of the corpus that reads memory.

## 2. Sixteen have none, in three classes
| class | headlines | why no twin is owed (the check) |
|---|---|---|
| the compiler's generic theorems | `compile_x86`, `compile_x86_noovf`, `compile_x86_proved` | They are about every term, not a program: their statements (spans by stmt_end.py's rule: 2,076, 1,593 and 1,844 characters) name no translated term (`tl_…`) and no typed instance (`eTy…`). Control: `crc32_x86`'s statement names `eTy` and `tl_crc32_cv_crc_table_init`. Each hardened program already applies them (below). |
| the toys | `u32_add_x86_concrete`, `…_concrete5`, `…_proved`, `…_proved'`, `…_run`; `land_x86_concrete`, `…_proved`, `…_proved'`, `…_run`, `…_run11` | Their programs read no memory, so hardening does not change them. Asked of T: for each of TL_u32_add, TL_u32_add_nd, TL_land, TL_land_nd exactly one flag set reprints the committed file byte for byte (`--layer`; `--layer --no-default` for the `_nd` files), and with `--poison-join` added, or the full hardened intake mode `--poison-join --movechk --movechk-formed`, each reprint is byte-identical to the plain one (0 loads, 0 stores in all four). Control: the same comparison on crc32_z (`--layer --no-default --cap-var`, reprinting TL_crc32_cv) CHANGES the term, 18 loads → 27. A twin would be the plain theorem verbatim. |
| G's re-derivations | `crc32_x86_of_gen`, `strlcpy_x86_of_gen`, `unesc_x86_of_gen` | **A gap, not a reason.** Each re-derives its program's x86 theorem from G (`S3.B.G.compile_x86_noovf`), a second route that cross-checks the first. Counted in the 15 files the hardened list names: ten apply G directly (X86Avj 2, X86TightEj 2, X86Ej, X86Fj, X86Kj, X86Mj, X86MjV, X86Sfj, X86Upj, X86Zj 3 each); five do not: X86Cvj, X86Svj and X86Uj (crc32, strlcpy, D6: composition through their instance files) and the two Item5 version files (which compose other x86j theorems). So exactly the three programs whose plain theorems carry an `_of_gen` cross-check have hardened theorems on the composition route alone. The earlier rows recorded these twins as not done (RESULTS-HARDENED-LJ-3: "Not done: a twin of `strlcpy_x86_of_gen`"), not as unowed. |

## 3. What follows
- The hardened intake is whole over the corpus's programs that read memory: no program with a load lacks a twin.
- The one gap is three `_of_gen` twins (crc32, strlcpy, D6): each a G application at the hardened typed instance with the
  plain `_of_gen`'s shape, its statement the hardened composition theorem's. STATUS-vir row 754 (queued).

## Limits
- The census reads the two committed lists and the named files' text; a headline absent from both lists is not seen.
- "Reads no memory" is T's verdict on the toys' committed objects (probes/int/*.O0.ll), not a reading of their C source.

## ADDENDUM 1 (2026-12-05, after row 754)
The gap in §2 is closed: `crc32_x86j_of_gen`, `strlcpy_x86j_of_gen`, `unesc_x86j_of_gen` (X86GenCSj, by G) with closed examples
(X86WitGenj); the hardened list is 19 / 0 at 1f7cb94 (RESULTS-HARDENED-GJ-1). §1–§2 describe the lists at 7bb719d and stand as written.
