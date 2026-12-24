# PRICE-CARES-ONE-RUN-BYTES: what the one run of row 1151 still lacks before it can be bytes: the call's reach, one image for every name, the stop behind the call; read and priced (row 1155)

2026-12-22, the 361st vir head, on b0ae011c. **No Lean was run for this page and nothing in it is a result.** Each fact below was read in the tree by the author of rows 1147 to 1151, and then once by a reader who did not write it (row 1156, the same night: 1 HIGH, 1 LOW, 5 NOTES, each taken on this page, the HIGH marked where it stood; the reader found no reason in the tree against the caller at `A0`, and did not judge the price); where a fact is a reader's and not re-read, it says so. PRICE-CARES-CALLER-CODE is the pattern.

## What stands, and the three gaps

`one_run_u` and `one_run_c` (`Brownfield/S2B/OneRun.lean`): the compiled count, the caller's sixteen instructions and its call, and a compiled name writer as ONE run of ONE program, for every name on the bug. RESULTS-CARES-ONE-RUN lists what they do not say. Three of those limits stand between the theorem and a run of bytes:

1. **The call's reach.** The caller stands at `AH` = 0x2000E0000000, 3.5 GiB above the writer's base, and the assembler's call (`callA`) is the form of five bytes with a 32-bit distance, which reaches 2 GiB. As bytes this call does not exist.
2. **One image per length of name.** The name's number of cells is an immediate of the caller.
3. **Nothing behind the call.** No theorem says what the image holds at `retA`, so nothing is said of the next step, and nothing says that the run is at `retA` only once.

## 1. The call's reach: a place within reach exists, and row 1147 already stood on it

**Read:**
- `s3/S3/Lower3.lean`: the assembler's instruction `AI` has four forms, `op`, `jccA`, `jmpA`, `callA`, and the three branch forms are of fixed length with a 32-bit distance (`.callA a => ⟨.call (.rel (a - (pc + 5))), 5⟩`). The straight-line language of `Brownfield/WrapExec.lean` (`SL`) has `st`, `ld`, `movi`, `lea`, `stIdx`, and no call. **CORRECTED after the non-author read, which found the next sentence of this bullet FALSE as first written** ("Neither has a call through a register. That would be a new form in the assembler and its step lemma, which are s3/'s"): the form `op` carries ANY instruction of the model, and the model has a call through a register or a memory operand (`JmpTarget.indirect`, `X86/Syntax.lean`; by the reader's reading of `X86/Semantics.lean` its step reads the target, asks that it is canonical and pushes the return address). So `AI.op` of such a call is a term of the assembler today and is placed with no change in s3/. What is missing is its step lemma, and that can stand in this layer, as `leaD` and `stepP_leaD` do in `WrapExec.lean`. The tree's own runner of bytes reaches the writer that way (`callq *%rax` in `s4/run_cares.c`). **So there are two ways to a call that exists: a place within reach (below), or a call through a register from where the caller stands (`movi rax base`, then the call: one instruction more, a new step lemma, the call's length from the table). The second is NOT PRICED on this page.**
- `TwoPassCode.lean`: for a table of instruction lengths of at most 15 (the premise of all three theorems), no instruction of a writer starts more than 2^30 above 0x200000000000 (`PRu_range`, `PR_range`), so none above 0x200040000000; none of the count starts under 0x200080000000 (`PKr_range`). **No instruction of the three codes STARTS strictly between 0x200040000000 and 0x200080000000, 1 GiB.** (A writer's instruction may start AT the lower edge and reach 14 bytes in; no theorem states where a code ends.)
- `CallerCode.lean`: row 1147's place is `A0` = 0x200060000000, the middle of that gap: 0.5 GiB above the writers' bound and, with the caller's 255 bytes at most, 0.5 GiB under the count's base. From `A0` the call's distance is at most 0x60000000 + 245 = 1,610,612,981, under 2^31 = 2,147,483,648. (The note that opened this row took `A0` to be inside the writers' bound. It is not: 0x60000000 is over 2^30.)
- Row 1150's image has the caller at `AH`, and its lemmas `caller_not_under` and `under_in_img3` (`CallerImage.lean`) are one-sided ("at an address under `AH` the image fetches what q fetches"), which is enough only when every other code stands under the caller. At `A0` the count stands above it.

**What a caller within reach needs** (a twin of `CallerImage.lean` with the place changed, by a generator, and `OneRun.lean` on it):
- `caller_apart`: an address under the place, or over the place plus the caller's bytes, is the address of no pair of the caller. Both bounds are in the tree: `asm_at_ge` (`CaresOwnOnly.lean`) and `asm_at_le` (`X86Concrete.lean`).
- `outside_in_img3` in the place of `under_in_img3`; the four containments, the count's by the lower bound of `PKr_range`, the writers' by the upper bound of their `_range` theorems; `ret_canonical` at the new place.
- **`call_reach`, new: the caller's call has a distance that fits 32 bits with a sign.** From `caller_bytes`. This is the sentence that rows 1147, 1150 and 1151 never asked.
- `OneRun.lean`: the place is a name in its statements and in `cpuA`; its three run lemmas take the containments as they are.

**What it does not give: the reach of the compiled codes' OWN branches.** The model asks no reach of any call or jump (its step asks a canonical target; that premise is s3/'s and x86lean's, not this layer's). A checker that this layer can state over an image: every pair whose instruction is a call, a jump or a conditional jump has a distance that fits 32 bits with a sign. For the caller that is `call_reach`. For the count and the writers it would follow from the `_range` theorems IF every branch of a compiled code goes to an address of that code; **I did not read s3/ for that, and it is not priced.** A first probe is one run: whether the kernel can decide the checker on one closed table.

## 2. One image for every name

**Read:**
- `callerL len` (`CallerCode.lean`): two of the sixteen are `movi rax len` and `st r12 8 rax`. The cell at r12 + 8 is 0x2001000FFFE8, the count's own second argument cell.
- `CalledK` (`RanKv.lean`): the machine at the count's call ALREADY holds the name's number of cells in that cell (its field `arg1`). The caller writes it again as an immediate because no theorem says that the count's run keeps its argument cells (`kv_ran_frame`, `RanKvFrame.lean`, gives the answer in its cell, and the name's cells as they were; as PRICE-CARES-CALLER-CODE read it, also B cells from the buffer's address on as they were, B up to 2^32: that clause was not read again by the author; the reader of row 1156 read it and found it as said, and found no theorem on the cell 0x2001000FFFE8 after a run).

**Two ways:**
- **(a) The length in a cell that the count's run is known to keep** (PRICE-CARES-CALLER-CODE named it): one premise more on the machine at the count's call (a cell behind the buffer holds the number of cells), and `movi rax cell`, `ld rax rax 0` for the `movi`: seventeen instructions and the call, eighteen steps. Then `callerL`, `callerAI`, `callerP`, `img3`, `img3U`, `img3C` and `retA` lose `len`, and the theorem is about ONE program. What moves with it: `callerAI_len` (18), `caller_bytes` (at most 270, so the 255 of the module's header, of its pages and of one red's message), every "17" and "n1 + 17" of `OneRun.lean` and its pages, `callerMem`, and `count_ran`, which must hand the cell on from `kv_ran_frame`'s frame clause.
- **(b) A frame theorem for the count's own argument cell.** Then the caller needs no length at all and loses two instructions. It is a theorem about the compiled count's store, not about this caller; not read further, not priced.

**What (a) does not give:** where the number comes from. It stays a premise on a cell, as `arg1` is today.

## 3. What stands at `retA`

**Read:**
- `X86/Program.lean` of the x86lean package (`stepP`): where the program has no instruction at the machine's address, the step halts the machine ("no instruction at RIP").
- A non-author read of row 1151 saw from the definitions that the image holds no instruction at `retA`: the caller's last pair, the call, stands at `retA` − 5, and the other codes' pairs stand elsewhere. No theorem says it. `asm_at_le` is not enough as it stands: it gives "at most the place plus the bytes", and `retA` IS the place plus the bytes. *(The reader of row 1156: less is needed than this page first said. Every instruction of the assembler has a size of 1 or more with no premise, and for `retA` alone it is enough that the last pair is the call at `retA` − 5 and that `asm_at_le` holds of the sixteen before it.)*

**What it needs:** `none_at_ret` (one lemma with the strict bound, on the twin of section 1), and then two corollaries of `one_run_u`:
- one step further the machine is stopped. **This is the model's halt for leaving the program, not an exit of the library**; the page must say so.
- `back_unique` (`CaresOwnOnly.lean`) at `retA`: n1 + 17 + n2 is the ONE number of steps at which the run is not stopped at `retA`. It gives nothing at `AH` or at the writer's base, where the image has an instruction.

## The price

| what | Lean runs, reds counted |
|---|---|
| section 1: `CallerImage` at the place within reach, `call_reach`; `OneRun` on it | 4 (two modules, each with its mutants) |
| section 3 with it: `none_at_ret`, the stop, the one number | 1 more, or none if it rides the `OneRun` twin |
| section 2 (a): the caller of seventeen and the call, twins of `CallerCode`, `CallerImage`, `OneRun` | 6 to 8 if it is done alone; 3 to 4 more if sections 1 and 3 are built in the same twins |
| all three in one set of twins | 7 to 9; stop at 11 |

The measure behind it: rows 1147, 1150 and 1151 took 5, 2 and 2 runs. `caller_called` is proved through the straight-line executor, and its first proof was the 5. The less sure part is section 2: a caller of seventeen changes the executor's run and every number of steps, and "by a generator from the old proof text" has not been tried on `CallerCode.lean`.

## What none of it would give

- **Bytes.** The seventeen or eighteen instructions through s4/'s decoder and runner is a row of s4/'s kind, after this. s4/'s runner calls the writer through a register today; a caller as bytes would be the first direct call.
- **The first call.** The machine at the count's call stays a premise.
- **The library's caller.** No allocation, no test of the count against the library's limit.
- **The reach of the compiled codes' own branches** (section 1).

## Is it worth a row?

Sections 1 and 3 together: yes, 4 to 5 runs. Today the pages must say that the caller's call is no call of five bytes, which is the one limit of the three that leaves the theorem without a processor to be about (the theorem is of the model and is not false; no processor has a call of these five bytes over this distance), and the cure is a place that the tree already has. Section 2 is worth a row after that, not before: it changes every count of steps on the pages of three rows, and it should be built once, on the place that stays.
