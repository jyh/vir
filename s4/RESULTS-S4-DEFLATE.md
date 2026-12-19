# RESULTS — S4 for DEFLATE: the compiled program as bytes, decoded, and run against zlib

The predictions are `PREDICTIONS-S4-DEFLATE.md`, pinned at 1973f14b before any instruction of the program was printed. This page
scores them. Its addendum, for the second machine, is pinned at 11e6331b. Nothing proved is edited, and no theorem is added.

**In one line:** the DEFLATE program that the compiler emits is 14,173 instructions, 60,966 bytes. The bytes decode to exactly the
instructions of the Lean `Program`, and run on an x86-64 processor they give zlib 1.4's answer on all 313 test streams.

**Two machines ran it.** The first is Rosetta 2, Apple's translator for x86-64 code, on an Apple-silicon Mac. The second is a GitHub
Actions runner, a virtual machine on an AMD EPYC 7763. Their per-stream tables are byte-equal.

## What was run
- **The program:** `lower3 ilen T main base` with the driver loop at H, the program of `K7.deflate_x86_NS` (k7/K7/DriverKS.lean).
  `ilen` is the assembler's length for each instruction (`lengths.tsv`, 197 distinct texts).
- **Everything again:** `s4.sh NAME WORK`, about 26 seconds here. Run s4-005 is the one scored. Its logs are `logs/s4-005-a.log` and
  `logs/s4-005-b.log`, both `saltbuild EXIT=0`. Per stream: `S4-RUN-1.tsv`. Run s4-006 repeats it with the committed
  image compared, and changes no file.
- **On the x86-64 processor:** `.github/workflows/s4-hardware.yml`, run 50465880715 at 45d8c8a3. It runs the committed image
  `s4/image/`, which `s4.sh` compares with the one it assembles.
- **The oracle:** zlib 1.4 from its release tarball, sha256 as pinned in `deflate/DECLARATIONS-DEFLATE.md`, Addendum A2, built again.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SF1 | no and, or, shift, division or cmov | **HOLDS** | mov 8,618 · jcc 1,841 · cmp 1,283 · lea 901 · sub 531 · test 427 · add 223 · ret 126 · setcc 105 · jmp 55 · call 21 · push 20 · pop 20 · imul 13 (loop included) |
| SF2 | 5,000 to 200,000 instructions (a guess) | **HOLDS** | 14,173, and 11 in the loop |
| SF3 | the decode agrees, N of N, and ends where `bytes` says | **HOLDS** | 14,173 of 14,173, and 11 of 11; 60,966 bytes on both sides |
| SF4 | repaired reading: zlib's verdict and bytes on every stream | **HOLDS** | 313 of 313; 232 accepted, 81 rejected; 9,033,002 bytes of output |
| SF5 | literal reading: disagrees on X5 run 1's 47 streams | **HOLDS** | 47, the same streams |
| SF6 | no exit with RES, OVF or FAULT at 64 KiB each | **HOLDS** | none in 626 runs; the deepest ENV is 256 bytes and the deepest STACK 184 |
| SF7 | on an x86-64 processor the per-stream table is byte-equal to the local one | **HOLDS** | `cmp` rc 0 on the 626 rows: 313 of 313 agree with zlib, and the same 47 disagree on the literal reading |

## The controls
| id | the change | predicted | measured |
|---|---|---|---|
| SR1 | `add rax, rcx` is printed with the wrong register | exactly its instances differ | 204 of 204, nothing else |
| SR2 | one entry of the length table is 1 too large | the comparison fails | fails, 13,572 of 14,173 differ; the assembler step also refuses the table |
| SR3 | one byte of the code changes | the first difference is at that byte's instruction | that instruction, and only it |
| SR4 | one index check's `jge` becomes `jl` | at least 1 stream differs | all 313, with the FAULT exit |
| SR5 | one byte of one expected output changes | that stream and no other | that stream and no other |
| SR6 | SR4's byte, on the x86-64 processor | red | red: all 313, with the FAULT exit |

SR2 was run on the first address layout (log s4-003-sr2), the others on the final one.

## What went wrong on the way
- The first layout put the code near 8 GiB with `MAP_FIXED`, which replaces whatever is mapped there. Three hand-picked runs passed, and
  the full run then died inside Rosetta. The addresses are now in an empty range, and the runner stops if one is taken.
- After that move, one score was taken on a stale image, because a failed step did not stop the next. It read 0 of 313. `s4.sh`
  stops at the first failure.
- The first elaboration of `Emit.lean` failed on an ambiguous name, and its log was replaced under the same name (s4-001).
- `compare.py` first crashed on an optional register in Lean's `repr`.
- The job's second run (50466594622, at 6977fa6d) failed before it ran the program. The zlib site answered with something that was
  not the tarball, and the hash check refused it. The job now tries the next mirror until the hash matches.

## Limits
- **One x86-64 processor model**, inside a virtual machine. The job that ran there reads no Lean: that its image is the proved
  `Program` is SF3's check, made locally.
- **It is a test on 313 streams.** The theorem covers every input up to its size premises. The test covers the step from instructions
  to bytes, which the theorem does not.
- **The room figures are measurements.** The theorem does not exclude the RES exit, and these runs do not bound it.
- **The C loader is trusted.** `run.c` writes the memory image of `AtHead` and `initStore` by hand. A wrong image would most likely show
  as a wrong answer, and none was seen.
- **XED is trusted** for the decode, and its errors would have to agree with the assembler's to hide. No second decoder was run.
- It is raw DEFLATE: no gzip header and no CRC-32.
- No non-author read yet. No speed figure: each step of the loop walks the whole dispatch, and nothing was measured.
