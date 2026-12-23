# STATUS-vir row 524: `land` (C &&) on the same concrete layout and witness — predictions, pinned BEFORE the probe

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. Rows 521's steps 2–4 did this for u32_add:
`layU`, `layU_ok`, `asm_at_le`, `canonical_of_lt`, the 94 sizes at a free a, `cpuU` and `driverCall_u`. This row asks how much of
that is per-program. The claim under test: for a second program, with branches and a phi, only ARITHMETIC is new (its size list,
its needs). No proof is new except the instantiation. **When this file is committed, neither file below exists.** The writer is
also the builder.

## The objects
- `attempts/LandProbe.lean` (an audit build; `pp.deepTerms true`). At free a and b it reduces:
  - land's instruction count and its per-instruction sizes, with their sum;
  - `needW` of main, the table's needs and the table's length;
  - stubHead's bytes.
  It also reduces the size list at a = 1, b = 1, for comparison.
- `Brownfield/X86ConcreteLand.lean` (library):
  - `sizes_l (a b)`: the list by `rfl`, WRITTEN BY A SCRIPT from the probe's log;
  - `bytes_l`, by the closed sum;
  - `hcanon_l`, by `asm_at_le` and `canonical_of_lt` as `hcanon_u`;
  - `land_x86_concrete (a b)` from `land_x86_proved'`, and `land_x86_run` at `cpuU` with `driverCall_u` unchanged.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| LD1 | At free a and b, every reduced quantity prints as a numeral (or a list of numerals), with sizes only in {1, 5, 6, 15}. The size list equals the one at a = 1, b = 1. needW of main and every table need are ≤ 16, so `layU` serves unchanged. | the probe's log, the lists compared by a script | a term mentioning a or b, a different list, or a need > 16 | blind |
| LD2 | `land_x86_concrete` closes. Its printed explicit hypotheses are the four i32 bounds, `DriverCall layU [] m s`, `s.rip = base0`, the run and `Atom.eval`. `land_x86_run` closes with only the four bounds and the run. Axioms are at most propext, Classical.choice and Quot.sound. | the bf log | another hypothesis, an error, or another axiom | blind |
| LD3 | No lemma of rows 521's steps 2–4 changes. The new library file adds only `def`s for land's C and P, `rfl`/`decide` facts and the two instantiations. | the git diff of the row | an edit to X86Concrete.lean or X86Witness.lean | blind |
| LD4 | 2 builds (the probe, the library file). | `saltbuild EXIT=` | more than 2 | blind |

**What would show this file wrong:** a row edited after either file is committed.
