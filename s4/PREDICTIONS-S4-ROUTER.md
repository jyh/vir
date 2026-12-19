# PREDICTIONS — S4 for the message router: the compiled program as bytes, decoded, and run against its Lean source

Pinned 2026-12-19, off f0306977 (the branch of S4 for DEFLATE), before any instruction of the compiled router is printed, assembled or
run. The router F (`l3/VIRL3/Router.lean`) is the program the compiler was built for. `K7.router_x86` proves its lowering, and
`K7.five_exits` proves its five exits on the x86 model. Its bytes have never been decoded or run. Nothing proved is edited here, and
no theorem is added. The method is `PREDICTIONS-S4-DEFLATE.md`'s; this page states only what differs.

## The programs that are tested
- **The checked router:** `lower3 ilen T main base`, with `(main, T) = lower2T [tcap] F []`. It is the program of `K7.router_x86`.
- **The unchecked router:** `lower3u` of the same code, the program of `K7.router_triple_x86_proved_p`. It has no index checks, and
  its theorem asks that sender and topic are below 4.
- `ilen` is the assembler's length of each instruction, as before.

## How the run differs from DEFLATE's
- **One call, no loop.** The machine starts at `base` in `DriverCall`'s state, with a return address on the stack. It comes back with a
  status word: DONE 0, FAULT 1, OVF 2, RES 3.
- **The oracle is the Lean source program, not another implementation.** Lean runs F by its own step function (`stepFn₂`, the one
  `run₂` iterates) on the same world. The comparison covers all 87 cells, not only CODE. The expected outcome is:
  - OVF, if the checked run (`stepFn₂C`) stops at a step whose arithmetic leaves the signed 64-bit range;
  - else DONE, if the source run ends in `ret`; else FAULT, because the source run has no step.
  - In each case the cells are the source's cells at that point.
- **The capability is not at 0.** `five_exits` places the world at address 0, which no process may map. The theorems hold for every
  base `p ≥ 0`, so here `p = REGION / 8`, and the source run uses the same p.
- **The population** is `router_worlds.py`'s: 1,165 worlds, sha256 of the file bbabfd60950022284e1c961a09ae00eb0008091abaeb4f2e4e700eff776a1e83. It is written
  and counted before this page is pinned, and no world has been run.

| class | worlds | what it holds |
|---|---|---|
| w | 5 | the five inputs of `five_exits` |
| a | 256 | every sender and topic, four ACL values, four token counts |
| l | 72 | LEN at its edges |
| m | 64 | each bit of the magic changed, and random magics |
| o | 128 | sender and topic any 32-bit number |
| v | 128 | wire cells that are not bytes |
| r | 512 | random frames inside the contract |

Outside class w, the CODE cell and the length cell start at a value the router never writes, so a missing store shows.

## Predictions
The counts of RF1 are derived by hand from the code generator (`s3/S3/Lower3.lean`, `gen`) and F's text. Nothing was evaluated.

- **RF1, the size.** The checked router has exactly **731** instructions: mov 427 · jcc 97 · cmp 57 · lea 43 · sub 30 · test 20 · add 16 ·
  imul 10 · ret 10 · setcc 4 · call 4 · push 4 · pop 4 · jmp 3 · and 2. The unchecked router has exactly **651**: 80 fewer, four for each
  of its 20 memory accesses (jcc −40, cmp −20, test −20).
- **RF2, the decode.** Every instruction of both images agrees (address, length, operation, operands), and the last one ends where
  `bytes` says the code ends.
- **RF3, the five exits.** The five worlds of class w return DONE with CODE 1, 2, 2, 2, 0, in `five_exits`' order.
- **RF4, the population.** On 1,165 of 1,165 worlds the status and all 87 cells equal the expected ones. At DONE the result is the
  capability: `r13` = 2, BUF holds REGION and 87. Every return has `rsp` = rsp0 + 8, and no byte changes outside the region, ENV,
  STACK, BUF and the control block.
- **RF5, the room used.** Deepest ENV 208 bytes from its top, deepest STACK 40, and exactly 5 words of BUF.
- **RF6, the static measures.** Lean evaluates `envM main 2` = 35, `frD main` = 1 and `needW main` = 5.
- **RF7, the RES exit.** Five worlds (w-trunc, w-magic, w-acl, w-rate, and a-23-1-1 for the emit path) are run at every ENV room from 0
  to 288 bytes below `env0` in steps of 8, and at every STACK room `rsp0 − stkLo` from 16 to 64 in steps of 8.
  - The refusal for a short frame: RES below 24. At 8 and 16 the CODE cell is already written.
  - The three refusals with CODE 2: RES below 160. At 144 and 152 the CODE cell is already written.
  - The emit path: RES below 192. At 144 and 152 the bucket is already decremented; at 160 and 168 CODE is also written; at 176 and
    184 the length is also written.
  - STACK: the short frame never gives RES; the other four give it below 32, with no cell changed.
  - At `8 · envM` = 280 bytes and `16 · (frD + 2)` = 48 bytes, the theorem's own bounds, no run gives RES.
  - ⇒ **RES is not a transaction.** The theorem says so (its RES clause gives the memory at the reached state), and this shows it.
- **RF8, the unchecked router.** On every world with sender and topic below 4 (941 of 1,165) it gives the same status and cells as the
  expected ones.
- **RF9, the DEFLATE image is untouched.** The printer takes the program as a parameter now; `s4.sh` still produces the committed
  DEFLATE image, byte for byte.
- **RF10, an x86-64 processor.** The per-world tables made on a GitHub Actions runner are byte-equal to the ones made here under
  Rosetta 2.

## Controls, each predicted red
- **RR1.** `add rax, rcx` is printed with the wrong register: exactly its 13 instances differ in the decode.
- **RR2.** The first `jge` of an index check becomes `jl`: all five worlds of class w differ, each with FAULT.
- **RR3.** The constant 24 of the length test becomes 25 in the bytes: exactly the 597 worlds whose LEN is 24 differ, and each
  returns CODE 1.
- **RR4.** One cell of one expected row is changed: that world and no other.
- **RR5.** The unchecked router is run on the 224 worlds its premise excludes. At least one world differs from the expected table: the
  premise is needed.

## What this will not show
- It is a test on 1,165 worlds. The theorem covers every world; the test covers the step from instructions to bytes.
- The C loader is trusted, as before, and so is XED. The worlds are read twice, once by Lean and once by C.
- No speed figure.

## Addendum 1 (2026-12-19): the loader's mistakes, and which instructions run. Pinned before either is measured
RF1 to RF8 and RR1 to RR5 were scored before this addendum was written. It comes from the non-author read of S4 for DEFLATE, which
found seven wrong start states that still gave 313 of 313 there. So a trusted loader needs more than a right answer.

**RR6, the loader.** The runner is built with one field of the start state wrong, and the two runs of the checked router are scored:
the population (1,165 worlds) and RF7's rooms (220 runs). Predicted, rows that differ:

| the wrong field | population | rooms |
|---|---|---|
| ENV's low bound is 0 | **0: not seen** | exactly 87, the rows that should read RES for ENV |
| STACK's low bound is 0 | **0: not seen** | exactly 8, the rows that should read RES for STACK |
| r12 is 8 too low | all 1,165 | all 220 |
| rsp is 8 too low | all 1,165 | at least 1 |
| r14 is 8 too high | at least the 940 that should read DONE | at least 1 |
| rbx is 8 too high | all 1,165 | all 220 |
| the capability's base is one cell too high | at least the 940 | at least 1 |
| the capability's length is 86 | at least the 940 | at least 1 |
| the capability's length is 88 | at least the 940 | at least 1 |

So two fields are invisible to the population run, and only the room run sees them.

**RF11, the instructions that run.** Each instruction in turn gets a breakpoint (`int3`) as its first byte. It runs if some world then
dies at a breakpoint. With the 1,165 worlds and RF7's rooms, 731 of 731 instructions run. With the 1,165 worlds alone, 727: the four of
the RES exit do not. Of the unchecked router's 651, on RF8's 941 worlds, 643 run: the RES exit's four and the FAULT exit's four do not.
This measures which instructions run, and not which conditional jumps go both ways.

## Addendum 2 (2026-12-19): RF10 is false as pinned, and what replaces it, pinned before the next run
The first job on an x86-64 processor (run 50469825954, at bbe79761, an Intel Xeon Platinum 8573C) agreed with the Lean source on 1,165
of 1,165 worlds, and its table was **not** byte-equal to the local one. So RF10 is **false**. The first row that differs is `v-7`, an OVF,
in the column `r13`. The program writes r13 only when a `ret` runs, and 20 worlds leave by OVF before the first one. There r13 is
whatever the C compiler left in it. `DriverCall` says nothing of r13, and the comparison of a world reads it only at DONE. The runner
did not set it, and the table printed it.
- **The change:** the runner sets r13, rcx and rdx to its fill pattern before the call.
- **RF12.** With it, the local tables do not change by a byte (the local compiler happened to leave the pattern in r13). The three
  tables made on the x86-64 runner are byte-equal to them, and RR2 to RR6 are red there as here.
