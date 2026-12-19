# PREDICTIONS — S4 for DEFLATE: the compiled program as bytes, decoded, and run against zlib

Pinned 2026-12-19, off master c4c2ddc7, before any instruction of the compiled program is printed, assembled or run. The compiler's
object (`object-COMPILER/OBJECT-COMPILER.md`, stage S4) says: bytes from an assembler, "TESTED, NOT PROVED: decode with XED and
compare it with the S3 Program, then a differential run on hardware". That has not been done for DEFLATE. Nothing proved is
edited here, and no theorem is added.

## The program that is tested
- `P = lower3 ilen T main base` joined with the driver loop `loopCode base env0 X H`, with `(main, T) = lower2T [tcap] stepT []`.
  This is the program of `K7.deflate_x86_NS` (k7/K7/DriverKS.lean): `hsub` asks that P contains lower3's code and `hcode` that the
  loop is at H.
- `ilen` is a parameter of the theorem, with `1 ≤ ilen o`. Here it is the length the assembler gives each instruction, so the
  addresses in P are the addresses of the bytes.
- The checked form (`lower3`), not the unchecked one.

## How it is tested
1. **Print.** A Lean program prints each `(address, instruction)` of P twice: as assembler text, and as Lean's own `repr` of the
   instruction. The two are written by different code.
2. **Assemble** from the text. Branches are emitted from their 32-bit displacement, in the fixed forms S3 states.
3. **Decode** the bytes with Intel XED (the library, its operand fields, not its text) and compare each decoded instruction with the
   `repr`: address, length, operation, and every operand. The text is not used in the comparison, so a printing error shows as a
   difference and does not cancel.
4. **Run.** A C program puts the bytes, `initStore` and the layout (`AtHead`'s fields) in memory and jumps to H. The loop never
   returns, because DONE and REJECT are fixed points of the step. So the run is a child process on shared memory: the parent waits for
   the mode cell to read DONE or REJECT, or for the exit at X, then stops the child and reads the verdict and the output.
5. **Compare** with zlib on the 313 streams of `deflate/x5/`, under the same OUTMAX as X5's run.

The machine is an Apple-silicon Mac running x86-64 code through Rosetta 2. That is a translator, not an x86 processor. The
results page will say so beside every run figure.

## Predictions
- **SF1, the forms.** The operations in lower3's code for DEFLATE are within {mov, lea, add, sub, imul, cmp, test, setcc, push, pop,
  call, jmp, jcc, ret}. No `and`, `or`, shift, division or cmov appears.
- **SF2, the size.** P has between 5,000 and 200,000 instructions. (A guess; no count has been made.)
- **SF3, the decode.** Every instruction agrees: address, length, operation and operands, N of N, and the last one ends where
  `bytes` says the code ends.
- **SF4, the run.** With the repaired reading (`lit = false`), the native verdict and bytes equal zlib's on 313 of 313 streams.
- **SF5, the literal reading.** With `lit = true`, the native run disagrees with zlib on exactly the 47 streams on which
  `inflateLit` does (X5 run 1).
- **SF6, room.** With ENV and STACK of 64 KiB each, no stream exits with RES, and none with OVF or FAULT. The run records the
  deepest use of each. RES is the exit the theorem does not exclude, so this is a measurement on 313 streams and not a bound.

## Controls, each predicted red
- **SR1.** The printed text of one instruction form gets a wrong register: the decode comparison fails at exactly the instances of
  that form.
- **SR2.** One entry of the length table is 1 too large: the comparison fails.
- **SR3.** One byte of the code is changed after assembly: the comparison fails at 1 or more addresses, the first at that byte's
  instruction.
- **SR4.** One `jge` of an index check in the bytes becomes `jl`: the native run differs from zlib on at least 1 stream.
- **SR5.** One byte of one expected output is changed: the final comparison names that stream and no other.

## What this will not show
- It is a test on 313 streams. The theorem covers every input; the test covers the step from instructions to bytes, which the
  theorem does not.
- The C loader is trusted. Its memory image is written from the same definitions, by hand.
- XED is trusted for the decode, as x86lean states. A second decoder is not run.
- No speed figure.

## Addendum (2026-12-19): a run on an x86 processor, pinned before it is made
The run of `RESULTS-S4-DEFLATE.md` is under Rosetta 2. The object says hardware. The same image is committed as `s4/image/`, and a
GitHub Actions job runs it on a Linux runner of type `ubuntu-latest`, which is a virtual machine on an x86-64 processor. The job
builds zlib 1.4 from the pinned tarball, builds `run.c` with the runner's compiler, and prints the processor's name. Nothing in the
job reads Lean, so the link from the image to the theorem is still the local one (SF3).
- **SF7.** The runner's per-stream table is byte-equal to `S4-RUN-1.tsv`: every verdict, output length, reason code, and depth of ENV
  and STACK, in both readings. So 313 of 313 agree with zlib, and the literal reading disagrees on the same 47.
- **SR6.** With SR4's changed byte, the job's comparison is red on the runner too.
- **What would make SF7 false for a dull reason:** the runner maps something at one of the fixed addresses. Then the runner stops with
  "address … is taken", and no verdict is read.
