# DESIGN: one byte of data in one byte of memory (STATUS-vir rows 1000 and 1001). No Lean; two arms, their prices, and the one that is taken

## What is in the way
Every compiled function of the layer reads a C byte out of an 8-byte cell. So none can be given a real buffer, and no C program can call one. The factor 8 stands in these places:
| place | what it says |
|---|---|
| `VIRC.cellAddr b i = b + 8 * i` (compiler/VIRC/Word.lean) | the word machine's address of cell i |
| `Layout`, `MemRel` (compiler/VIRC/Layout.lean) | a region of n cells takes 8 n addresses, and each cell's word stands at its address |
| `ldChk`, `stChk` (s3/S3/Lower3.lean) | the machine's address is `base + 8 * index`, and a load or a store moves 8 bytes |
| `Rep wm mem live` (bridge/VIRBridge/Mem.lean) | the 8 bytes at a live cell are the cell's word. 11 files of s3/ speak of it, in 39 lines, 19 of them in Sim3.lean |
| `scaleLay`, `scaleMem` (S2B/LoaderB.lean) | the loader of the layer |

Not every cell is a byte. zlib's table has 32-bit entries, sudo's argument vector and c-ares's two result cells hold pointers or sizes. Which region holds bytes is known for each program: the hardened forms have a premise on each such region, every cell from 0 to 255.

## Arm A: the lowering reads and writes bytes
Two code forms change, `lea rcx, [rcx + 8 rax]; mov rdx, [rcx]` to `lea rcx, [rcx + rax]; movzx edx, byte ptr [rcx]`, and the store alike; the x86 model has both instructions. What it costs:
1. `Rep` with a placement: a live cell stands at a place of its own, in 8 bytes or in one. s3/ may not be edited, so Rel3, Sim3's two memory lemmas (about 830 lines), Step3, Place3 and StepsRun are copied by a script, as `mk_timesim.py` did for 2,565 lines.
2. Which load reads which region: an analysis of the compiled code, a tag for each word of the environment at each label, checked by a Boolean, as `okC` and the checker of row 992 are.
3. A new invariant: a byte region's cells stay from 0 to 255 at every step. A store must be shown to write such a value, at each site. This is the part that I cannot price well: it speaks of values, not of shapes.
Price: two to three heads, 15 to 30 builds. Gain: no extra memory, no copying, nearly the same speed.

## Arm B: copy in, run, copy out
A piece of x86 before and behind the proved program, proved once: a loop that copies n bytes into n cells of a scratch area, the call of the proved program, and for an output buffer a loop that copies back. No file of the compiler, the lowering or the bridge is
touched, and the proved theorems are used as they stand: `_fn` speaks of any state that meets `DriverCall`, and the wrapper makes one.
1. The copying loop: about 7 instructions a turn; one induction over `runP`. The pattern is K7/Driver.lean, the loop around DEFLATE's step.
2. The start state: `driver_behind`'s lemmas write words into ENV; the wrapper writes the capabilities, the scalars, the control block and the registers, about 20 instructions in a straight line.
3. The call form of row 1001 is the same piece of code: it takes rdi, rsi, rdx and rcx as the System V convention has them, and gives rax back. So rows 1000 and 1001 become one wrapper.
Price: one head, 6 to 12 builds. Cost for the user: 8 bytes of scratch memory for each byte of data, given by the caller, and about 7 instructions more for each byte, where `crc32_z` has 296.

## The arm taken: B, with the call form in it
- It gives what both rows are for, a function that a C program calls with its own buffer, at a third of the price, and no risk in the one part that cannot be priced.
- Nothing of it is lost if arm A comes later: the call form, the start state and the wrapper's theorem stay; the copying loop goes.
- First function: `crc32_z`, whose theorem has the answer in rax's place and no output buffer. Its table is 256 cells that the wrapper's caller sets up once. Second: strlcpy or musl's `dn_expand`, hardened, which need the copying back.

**What would show the choice wrong:** a caller for whom 8 bytes of scratch for each byte is not acceptable; then the order of the arms turns round. Or a wrapper whose proof needs the proved program's steps in between, and not its start and its end: then it is no wrapper.

Predictions are pinned in a page of their own before any Lean of the wrapper is written.
