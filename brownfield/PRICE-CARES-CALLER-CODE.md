# PRICE-CARES-CALLER-CODE: the caller's moves between the two passes of c-ares 1.11.0 as INSTRUCTIONS of the image, read and priced before any Lean (row 1146)

Written 2026-12-22 by the 357th vir head. **A reading and a price: no Lean was written or run for this page.** Every statement below about a theorem that does not exist is a plan, and the first build can refute it. The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

## What stands, and the gap

`two_pass_frame` (row 1139) and the two image theorems (row 1143) say: the compiled count runs and returns; THEN A FUNCTION IN LEAN, `glueC` (TwoPass.lean 126), changes the machine (`rip`, four registers, seven words of memory, the last of them the answer cell's word into the writer's fourth argument cell); then the compiled writer runs. Between the two runs the model does nothing: no instruction performs the caller's moves. The RESULTS pages of rows 1138, 1139 and 1143 say so. This page asks what it costs to make the moves a list of instructions in the image, so that the two passes are ONE run of ONE program.

## What the wrapper of rows 1000 and 1001 already has

The wrapper for CRC-32 is hand-written x86 around a compiled program, with its own proof. Read for this page: the headers and the statements of WrapExec.lean, WrapPro.lean, WrapRun.lean, WrapWit.lean (not their proofs).

| the wrapper has | where | serves the caller |
|---|---|---|
| `SL`: four straight-line forms (`st`, a store of a register at a register plus a constant; `ld`, the load; `movi`, a 64-bit constant into a register; `lea`) and a fifth for its loop; `SL.eff`, the effect of one on a machine; `execL` of a list | WrapExec.lean, GENERIC: names no program | as it is |
| `run_execL`: a list of them placed at `rip` in ANY program runs as `execL` in as many steps, is not stopped, and ends behind its bytes | WrapExec.lean | as it is |
| `execL_append` | WrapExec.lean | as it is |
| the step of a call (`stepP_callA`) and the sum of two runs (`runP_add`), as `tail_call` uses them | WrapRun.lean 29 and 42 | the two lemmas, not `tail_call` (it is about the wrapper's own tail) |
| a prologue that sets `rbx`, `r14`, `r12`, writes the two bounds and the argument words, with its effect proved (`pro_save`, `pro_set`) | WrapPro.lean | THE PATTERN: it is these moves for another layout; its text names the work area of CRC-32 |
| reading a word back through later writes by address arithmetic (`apart_toNat`) | WrapMem.lean, GENERIC | as it is |
| a program that is the compiled code's list and then the hand-written list at an address of its own; the hand-written list is found there (`wxCode`; `at?_app_left` and `at?_app_right` stand beside it) | WrapWit.lean | the pattern; row 1143 cut its lemmas |
| a run of a part is a run of the whole (`runP_sub`) | StepsMop.lean; cut in TwoPassImage.lean | as it is |

## How many instructions the caller is

With a `call` in place of `glueC`'s jump and its write of the return address (a call pushes the address behind itself, and the stack pointer is set one word higher first), **16 straight-line instructions and one call: 17.**

- four constants into registers (`movi`): `r14`, `rbx`, `r12`, `rsp`;
- five words that are constants of the caller, two instructions each (`movi rax`, then `st`): the two bounds, the name's address, the name's number of cells, the buffer's address;
- the size of the buffer, two instructions: `ld rax` from the answer cell, `st` into the fourth argument cell;
- the call of the writer.

Then the return address of the writer is not a free constant, as `ret1` is in `two_pass`: it is the address behind the call.

**The name's number of cells.** `glueC` takes it as an argument, and `kv_ran` says nothing of the argument cells after the count's run. As an immediate it makes ONE CALLER PER LENGTH of name, so one image per length. One image for every name needs the length in a cell that the count's run is known to keep: `kv_ran_frame` (row 1139) keeps the cells from the buffer's address on, up to 2^32 of them, with nothing asked of what they hold. The length kept in one of those, far behind the buffer, is one more premise on the machine at the count's call and one more instruction (18).

## What the first theorem would say

`caller_called` (a plan): the caller's list is placed at an address A in a program p; the machine is not stopped, has `rip` = A, holds Lu in the answer cell and l in the name's cells (the premises of `glue_called`, and `rip`). Then after 16 steps and the call the machine is the writer's machine at its call (`Called l Lu R`, with R the address behind the call). GENERIC in p, as the prologue's theorems are. It is `glue_called` with the function replaced by a run; `glueC` does not appear in it.

The last theorem (a plan): for the image of the count's list, one writer's list and the caller's list at A, and a machine at the count's call WHOSE RETURN ADDRESS IS A: for some N the run of the image for N steps is not stopped, is back behind the call, and the cells hold what `two_pass_frame` says. One run, one program, and neither `glueC` nor `atW` in the statement.

## The price: 6 to 8 Lean runs, reds counted

1. The caller's list and `caller_called`: 2 to 3. The risk is the tree's known one: a projection of a machine that is written as a run of updates can make Lean unfold the run; the prologue's proofs are the pattern that avoids it.
2. The image of three lists and the caller found in it: 2.
3. The one run, by `runP_add` over the count's run, the caller's and the writer's, each by `runP_sub`; closed on a machine as `cpu2` with its return address at A: 2 to 3. `tail_call` stood at 199,826 of 200,000 heartbeats in the wrapper: a lemma that ends in the call is cut smaller than that one, and profiled first.

**Not read:** whether the model's call asks anything of the distance between A and the writer (the wrapper stands 3 MiB under its program); the proofs of the files in the table.

## What it would NOT give

- **Not the library's caller.** The instructions are written by hand for s4/'s layout; `ares_create_query` allocates the buffer between its passes, and here the buffer stands at a constant address and nothing is allocated. The addresses stay immediates.
- **Not the first call.** The machine at the count's call stays a premise (`CalledK`), now with A as its return address.
- **Not the bytes, and no run on a processor.** The model keeps code outside memory. For the wrapper, s4/ decoded 49 instructions and ran them through a C prototype (row 1000); the same for 17 instructions is a row of s4/'s kind and is not priced here.
- **Nothing new about the bug.** What the cells hold after the writer is `two_pass_frame`'s.

## Is it worth a row?

**My reading: yes, at P3, by its steps.** It is the gap that the pages of rows 1138, 1139 and 1143 each name, the lemmas that carry it exist and are generic, and step 1 stands alone: `caller_called` is a theorem about 17 instructions whether or not the image follows. It comes behind the landing's own rows and behind a non-author read of the rows of the two passes, which have been read by nobody but their author.
