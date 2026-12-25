# O111 item 2: T emits the fixed-width layer — design (DEFAULTS) and predictions, pinned BEFORE the first change to T

Written 2026-11-30 by the 112th vir head on local branch `brownfield-layer`. It is `brownfield-spike` fd975f4, with vir master bba9714
merged in (b654254), so S1 has the layer (OBJECT-MODINT; RESULTS-18). **No line of `tools/llvm2s1.py` has been changed when this
file is committed.** The writer is also the builder, so every row is a COUNT read from T's selftest, the probes or the build logs.
Each row says whether it was written blind or INFORMED.

## What T does now (fd975f4, read from the code)
- Every LLVM integer SSA value is an unbounded `int`.
  - `add`/`sub`/`mul` with `nsw` or `nuw` become an `int` op plus a range test, whose failure is the canonical FAULT.
  - A flagless `add`/`sub`/`mul` is REJECTED ("wrapping needs a mod L1 lacks").
  - `trunc`, the shifts, the divisions and `and`/`or`/`xor` on integers fall to "outside the first subset".
  - zext from i1, i16, i32 and i64, sext from i8, and the unsigned compares are exact (rows 498, 501, 504), each through a
    context-dependent `int` reading: signed for `nsw`, and 0..255 for i8 cells.
- **That context-dependent reading is the defect class rows 498–504 kept repairing one construct at a time.** Item 2 removes the
  class rather than repairing a fourth instance.

## The design (each a DEFAULT: vir's, reversible by his word)
- **D1 Representation.** An LLVM `iN` value with N ∈ {8, 16, 32, 64} is a VIR `bits N` value, and `i1` stays `bool`. A constant is
  `.bits`. The alternative (keep `int`, and wrap each operation in `ofInt`/`toInt`) keeps the context-dependent reading, so it is
  not taken.
- **D2 The boundary.** A parameter arrives as an `Int` splice, as now, and enters as `ofInt N`. A returned `iN` is returned as
  `bits N`. The differential harness reads it signed or unsigned by the C return type: the same bits, two printings.
- **D3 Memory.** Cells stay `int`, so L2 is unchanged (OBJECT-MODINT §3). A store of an `iN` writes `toInt_u N` for N ≤ 32 and
  `toInt_s 64` for N = 64 (`toInt_u 64` is not in P_M). A load reads `ofInt N`. The round trip is exact at every N, and i8 cells
  keep T's 0..255.
- **D4 Indices.** A GEP index is read by `toInt_s N`, so a negative index is still an INDEX fault.
- **D5 Arithmetic.**
  - Flagless `add`/`sub`/`mul`/`and`/`or`/`xor` become `bin` at N.
  - `nsw` becomes `chk {add,sub,mul}Nsw`, and `nuw` becomes `chk …Nuw` (the ruled FAULT at the operation). With both flags, both
    `chk`s run on the same operands, so either condition faults, as LLVM's poison does.
  - `shl`/`lshr`/`ashr` become the `chk` shifts. `udiv`/`urem`/`sdiv`/`srem` become the `chk` divisions.
  - `exact`, and `nsw`/`nuw` on `shl`, are REJECTED and named.
- **D6 Compares.** eq, ult, ule, slt and sle become `cmp`. ne is the `not` of eq. ugt, uge, sgt and sge become `cmp` with the
  operands swapped.
- **D7 Casts.** zext, sext and trunc between two widths in {8, 16, 32, 64} become `zext p`, `sext p` and `trunc p`. zext and sext
  from `i1` become an `ite` to two `.bits` constants. trunc to `i1` is REJECTED and named.
- **D8 The spike's record stays frozen, except for one repair the merge forces (see "The base" below).** The generated
  `Brownfield/T_*.lean` files, and every proof over them, are T-at-fd975f4's object. They are not regenerated or edited. Item 2's
  outputs are new files (`Brownfield/TL_*.lean`), and its arms are new arms. Old arms that compare against the frozen files keep
  reading T at fd975f4 (`git show fd975f4:brownfield/tools/llvm2s1.py`).
- **D9 The reference interpreter** (`interp`, which mirrors compiler/VIRC/IRSem.lean) gains `MOp.apply` for the layer. Its
  correctness is checked against the native binary, never against itself.

## The base, READ before this file was committed (a reading, not a prediction)
- **bf-026** built the merge (b654254) with no edit to `Brownfield/`, at P2. It read **saltbuild EXIT=1**, with one error:
  `Brownfield/TemporalRun.lean:47:2: Missing cases: (Tm.letOp (Op.m (MOp.bin Bin.add Width.w8)) …`.
  - The cause: `ft_subst` enumerates `Op`'s constructors (free, alloc, load, store), and the layer added `Op.m`. `Tm.ft` itself
    has an `Op` wildcard, so it already covers `.m q`, and only the theorem is short of a case.
  - The two `sorryAx` readings in the same log (`after_free`, `sum_after_free`) follow from that error's recovery.
- **This is ERRATA-MODINT E1's hazard on a tree E1 could not see.** brownfield requires `compiler` by path, but it lives only on
  this local branch, so E1's population, derived from master's lakefiles at ad38799, did not contain it.
- **The repair, declared before it is made:** one case, `| .letOp (.m q) as _ e, …`, whose body is the `load` case's body. It is
  a case addition, no statement is edited, and it is the only edit to a file that exists at fd975f4. Its build is bf-027.
  `after_free` and `sum_after_free` must then read within the three.
- A first draft of this file carried a row TL6 predicting bf-026 green. bf-026 landed before the draft was committed, so the row
  was removed, never scored.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| TL1 | **Retired:** `u32_add` (flagless add) is ACCEPTED, and so is one new probe each for `trunc`, a shift, an unsigned division and a 64-bit `and`. | T's verdict on each probe | any of the five is REJECTED | blind |
| TL2 | **Agreement:** on every integer probe and every plant that T accepts, the differential harness reads 0 disagreements between T's interpreter and the native binary. A FAULT counts as agreement only where native UB or an ASan report sits at the same input. | `run_diff` / `probe_int.py`, all inputs | ≥ 1 disagreement | blind |
| TL3 | **The ruled fault:** on `s32_ovf`, T's term FAULTS exactly at a = INT32_MAX, and answers a + 1 elsewhere. | `probe_int.py` | any other fault set | INFORMED (T faults there now, by its range test) |
| TL4 | **S1 accepts T's output:** each new `TL_*.lean` checks `Fragment.ok … = true` and `compileS1 … = some _` by `rfl` or `decide`, with no hand step. | the bf build that adds them | any needs a hand proof, or fails | blind |
| TL5 | **Small:** item 2 closes (TL1–TL4 read) in **≤ 12** bf builds after the base's repair. | `saltbuild EXIT=` lines in `logs/bf-0NN.log`, bf-028 onwards (bf-027 is the repair's build) | > 12 | INFORMED (the spike took 25) |
| TL7 | **The frozen record holds:** beyond the base's one-case repair to `TemporalRun.lean`, no file under `Brownfield/` that exists at fd975f4 is edited by item 2. | `git diff fd975f4..<close> -- brownfield/Brownfield/`, read over the files present at fd975f4 | any other edit | INFORMED (bf-026 forced the repair) |

**Scoring:** at item 2's close (TL1–TL4 read) or at 2 vir heads, whichever comes first. A row whose part is not reached is
UNREACHED. **What would show this file wrong:** a row edited after the first change to T, or a count that the logs, T's selftest
and git cannot reproduce.
