# STATUS-vir row 524: `land` on the same concrete layout and witness — scored (PREDICTIONS-TARGET-LAND LD1–LD4)

Scored 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. The predictions precede the probe (54ea8ac) and the
library file (60a9808). The writer is also the builder. **A non-author read is OWED.**

| id | measured | verdict |
|---|---|---|
| LD1 | bf-078 (attempts/LandProbe.lean), EXIT=0. At free a and b: 913 instructions, sizes all numerals in {1, 5, 6, 15}, equal to the a = b = 1 list (tools/gen_sizes2.py checked it against the log's own count and sum); sum 13,280; needW of main 8; the table's needs [13]; table length 1; stubHead 35. Every need is ≤ 16, so `layU` serves unchanged. | **HOLDS** |
| LD2 | bf-079 (default limits): `sizes_l` (the 913-element list, by `rfl` at free a and b), `bytes_l`'s closed-sum `decide` and `needTbl_l` reached maxRecDepth or the heartbeat cap, 6 errors in all. bf-080 (depth 100000, heartbeats bounded at 2,000,000 on those three only): `sizes_l` and `needTbl_l` hit the heartbeat cap again, 4 errors. `land_x86_concrete` and `land_x86_run` print the predicted statements, but rest on the failed facts. | **FALSIFIED** |
| LD3 | No lemma of row 521 changed: the diff of row 524 touches neither X86Concrete.lean nor X86Witness.lean. `layU`, `layU_ok`, `asm_at_le`, `canonical_of_lt`, `cpuU` and `driverCall_u` were used as they stand. | **HOLDS** |
| LD4 | 3 builds for the library file (bf-078 to bf-080), and it is not green. | **FALSIFIED** |

After two same-direction failures the library file was moved out: `Brownfield/X86ConcreteLand.lean` became
`attempts/LandConcrete.lean`, a record. The library is as bf-075/bf-077 left it, and nothing imports the moved file.

## What it settles
- **For a second program, the proof is the same and only the arithmetic is new (LD1, LD3).** land's needs fit the same
  layout. Its proof file is u32_add's with C, P and four numbers changed.
- **The arithmetic does not scale by `rfl` at free variables.** The list route closed 94 elements at the default limits. It did
  not close 913 at 10× the heartbeats. The table's needs, one `all` over one body, also timed out at free a and b, though
  u32_add's closed. The cost is the elaborator's, as in RESULTS-TARGET-B3, and it grows with the code.

## What this does NOT claim
- That land's concrete theorem is out of reach. At fixed a and b the same facts are closed terms, as u32_add's were at a = 5.
  At free a and b they need a method whose cost does not grow with the elaborator's term. The structural route through S3's
  `bytes_gen`/`gsz` is the declared next candidate, for another head or a later row.
