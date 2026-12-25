# RESULTS-CJSON-X86-FAST: on their premises, cJSON_Minify's two x86 theorems hold of the program after the pass of FieldReads.lean, and their premises are met together at the one text "a", where the function has nothing to remove; green at the first build; this does not show that program changing a byte (row 1053)

2026-12-24, the 383rd vir head, local branch `row1053`. Predictions pinned at 207c7b3f5879 (PREDICTIONS-CJSON-X86-FAST) before the build. **Build 15 of at most 28: bf-1573, `saltbuild EXIT=0`.** The three files that were built have the pinned sha256 (they begin `aff13cce8894588b`, `388a094133ab79ac`, `287174ef064ee3b3`), read again after the build; no file under `Brownfield/`, `tools/` or `attempts/` differs from the pin's commit. Build 14, bf-1572, was the measurement of the sizes, with no prediction.

**The limit of this stage, first.** The closed calls are at the text "a". It has no white space and no comment, so the SPEC's answer is the text itself, and a program that returns 0 and leaves the buffer alone meets the conclusion there too. The program after the pass is not given the second witness's text " a" here, so nothing below shows it shortening a text. No machine is run.

| id | verdict | measured |
|---|---|---|
| F1 | **HOLDS** | `EXIT=0`, `saltbuild COUNTS err=0`; 0 error lines by the two-order pattern and 0 lines with the word `error` in the log's 12,794 lines |
| F2 | **HOLDS** | 3 `Built` lines: `Brownfield.S2B.FastCj` (7.4 s), `Brownfield.S2B.FastCheckA` (5.3 s), `Brownfield.S2B.ClosedCj` (41 s), jobs 1384 to 1386 of 1386; 511 `Replayed` lines |
| F3 | **HOLDS** | FastCheckA.lean prints 40 lines `IN SAME` and 40 lines `OUT SAME`; the log has 0 lines with `DIFFERS`. Lines 69 and 70 name `Brownfield.S2BX.cjson_minify_x86_value_fast`, lines 71 and 72 `Brownfield.S2BX.cjson_minify_x86_out_fast` |
| F4 | **HOLDS** | four `CLOSED` lines from ClosedCj.lean. 15:0 and 34:0 (`…_value_reaches_at`, `…_out_reaches_at`): "the old program's facts; decided: [hEnv, hStk]". 20:0 and 39:0 (`…_value_fast_at`, `…_out_fast_at`): "the program's facts evaluated; decided: [hEnv, hStk]" |
| F5 | **HOLDS** | FastCj.lean's lines 112 and 113 and ClosedCj.lean's lines 47 to 50: six lines, each `[propext, Classical.choice, Quot.sound]`. The log has 0 lines with `sorryAx`. It has 2,036 axiom lines in all; the other 2,030 are replayed from imports and were not predicted |
| F6 | **HOLDS** | 53.4 s from the wrapper's start line to its end line, the wait for the lock included. Footprint (`tools/footprint_guard_all.py`, limit 40 GB: watched 3 processes, stopped 0, 91 rounds): ClosedCj 1.99 GB, FastCheckA 0.32 GB, FastCj 0.28 GB |

## The five doubts
None came about.
1. The two needs of the program after the pass are accepted at `layZ`'s buffer of 64 words. They are still not measured as numbers.
2. `layZ`'s stub address is accepted for the new context.
3. No import was built again.
4. Both proofs of FastCj.lean were accepted as the generator wrote them.
5. ClosedCj took 41 s and 1.99 GB.

## Measured before the pin (bf-1572)
`SIZES Cj A=10 before=69047 after=14043 pieces-before=[19, 55, 68973] pieces-after=[19, 55, 13969]`: the pass takes 55,004 of the program's 69,047 instructions, all of them in the one table body. The count is of instructions as the generator writes them, each counted as 1, the stub and the three exits included. It is not bytes and not steps.

## What is shown
- `cjson_minify_x86_value_fast` and `cjson_minify_x86_out_fast`: the statements of the two `_reaches` theorems, with the pass around the program wherever the machine is meant, are theorems. On their premises (a closed text of bytes 1 to 255 for which the SPEC has an answer, a store whose region json holds the text and its NUL, a layout, a machine at the driver's call, and the two premises of room with the old numbers, 53 words of ENV and 2 + 2 frames, and the other premises of the `_reaches` statements, which RESULTS-CJSON-X86-TOTAL lists), there are a source store and a number of steps at which the x86 state of the program after the pass is R3-related to a done word state, with words VRel-related to the declared 0; and (out) each of json's cells reads the SPEC's buffer.
- `#pass_in` and `#pass_out` say that these two statements are the old ones with the pass put around the program, compared as terms.
- `cjson_minify_x86_value_fast_at` and `cjson_minify_x86_out_fast_at`: at the text "a", the count's store with the empty frame, the layout `layZ`, `ilen15`, `base0` and the machine `cpuZ`, every premise of each is met. The four facts about the code are the kernel's evaluation of the program after the pass, not the old program's.
- With these three files every generated file that `tools/check_generated.py` compares is again what its generator writes: 56 modes and 3 diffs, 0 not rc 0 (at the pin's commit, by the gates' run; a gate's output, it is not in the repository). On this branch two modes had not been rc 0 since the total form.

## Limits
- **The program after the pass is not shown to do the function's work** (the bold paragraph above). Its closed calls are at a text that it has only to leave alone. **Since build 16 (bf-1574) there is one closed call at a text that the function has to change:** RESULTS-CJSON-X86-FAST-WIT-B, the text " a", for `cjson_minify_x86_out_fast`.
- **The types of the four `_at` theorems were not printed in this build.** That no premise is left is the command's construction (it applies the theorem until no arrow is left, and the kernel checks the result); row 993's reader read it from the types for 84 theorems of other programs, and nobody has for these four.
- The two `_reaches_at` theorems repeat what the first witness showed (bf-1569) by another route; they are not a second witness.
- 14,043 against 69,047 counts instructions written. Nothing here says how many either program runs; the number of steps is under `∃` in every theorem.
- One text, one store, one layout, one machine. `ilen15` counts every instruction as 15 bytes; it is not x86's encoding.
- The 0 is declared: the C function returns nothing.
- **This stage has no red of its own.** The command's controls and the checker's are rows 993's and 995's, on other programs. `tools/mk_sizes_one.py` was run for two programs and refused twice as it should (an output that exists; a name that is no program); the block it keeps is `tools/mk_fast.py`'s text, and its one number for cJSON has no second reading.
- `tools/prebuild.py` refuses the three files on its `names` check: FastCheckA.lean and FastCheckB.lean declare the checker's three names each, by the generator's design since row 995; no module imports both.
- Read by its author alone.

**The fast form took 2 builds** (bf-1572, the sizes; bf-1573). Row 1053 stands at 15 of at most 28.
