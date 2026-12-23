# PREDICTIONS-WRAPPER: `crc32_z` as a function that a C program can call (STATUS-vir rows 1000 and 1001)

Written 2026-12-19, after `DESIGN-BYTES.md` (arm B) and before any Lean or assembler of the wrapper was written. The sources that the plan rests on were read; they are named.

## The function
`unsigned long crc32_z_proved(unsigned long crc, const unsigned char *buf, size_t len, uint64_t *work)`, in the System V convention: rdi, rsi, rdx, rcx; the answer in rax; rbx, rbp, r12 to r15 and rsp as they were. `buf` is real bytes.
`work` is the caller's: 8 bytes for each byte of `buf`, the 256 cells of zlib's table, already set, and the fixed areas of our compiler (ENV, STACK, the operand buffer, the control block).

## The plan
1. **Prologue**, a straight line of about 40 instructions: save the callee's registers and the caller's rsp in cells of `work`; write the six words of `DriverCall`, the control block, and r12, r14, rbx and rsp.
2. **Copy in**: a loop of about 7 instructions, `movzx eax, byte ptr [rsi + i]`, `mov [cells + 8 i], rax`. One induction over `runP`.
3. **`call`** of the program of `crc32_x86_fn`. The wrapper and that program are one program p that CONTAINS its code: `lower3_placedS` (s3/S3/Contain.lean) has the placement for such a p. `crc32_x86_fn` itself says `p = lower3u …`, so its composition is needed once more with
   "contains" in place of "is" (`s3_refines_sem` and the two `compile_x86_…_fn` of ParamsX86.lean).
4. **Epilogue**: the answer from the operand buffer into rax, the saved registers back, `ret`.
5. **The saved registers live in the frame store.** The theorem says what a run does to the cells of the store and nothing about other memory. But it holds for any store beside the function's own, σf, and the memory form gives that store's cells back unchanged. So the
   saved words are cells of σf. No new theorem about the run's writes is needed.

## Predictions
| id | prediction |
|---|---|
| WR1 | Steps 3 and 5 need no change to any proved file, and no statement about memory outside the store: `compile_x86_mem_fn`'s conclusion, `MemRel` of the final store, is enough to read the saved registers back. |
| WR2 | One step lemma is missing, the byte load (`movzx` from memory); the other instructions of the wrapper have theirs in s3/S3/. |
| WR3 | `crc32_wrapped`: from a state as a C caller leaves it, with the work area as above, the program reaches the return address with rsp 8 higher, the CRC-32 of the bytes of `buf` in rax, and the six callee-saved registers as before, within a + b · len steps, b being at most 310 (296, and the loop's turn). Standard axioms. |
| WR4 | The bytes of `buf` are NOT proved unchanged by it: they are in no store. This needs a statement on what a run writes, and is left as a limit. |
| WR5 | 6 to 12 builds of the author's files, less than 900 lines. |
| WR6 | As machine code, called from a C program through its own symbol on the 693 inputs of row 986: zlib's value on each, and the callee-saved registers kept. |

## The controls, named before they are run
| id | the change | must fail in |
|---|---|---|
| WX1 | the loop stops one byte early | the copying lemma; as bytes, the runs |
| WX2 | `movsx` in place of `movzx` | the copying lemma, for a byte above 127; as bytes, the random buffers |
| WX3 | the epilogue takes r12 back from a cell of the function's own buffer | the proof that the register is as before |
| WX4 | a work area that overlaps `buf` | a premise of the theorem |

## What would show the plan wrong
- WR1: the memory form ties only the cells that the source theorem speaks of. `crc32_z`'s value theorem has the frame store in its precondition; if its conclusion does not give σf back, step 5 needs the memory form of the source theorem first, and that is a build of another kind.
- A condition of `Lay3.Ok` that a work area in one block cannot meet for every address that a caller may choose, alignment or the 2^47 of a canonical address: then the theorem has a premise on `work` that a C caller must know.

## Addendum 1 (300th head, 2026-12-19 14:5x PST): the closed witness of `crc32_wrapped`, pinned before any line of it is written
`crc32_wrapped` (WrapCrc.lean, 2f872d52) has 24 premises. Until one closed program and state meet them all, it may be vacuous. The witness is a new file, WrapWit.lean; no proved file is edited.
| id | prediction |
|---|---|
| WW1 | `crc32_wrapped_at`, a term with no premise, its type inferred: `crc32_wrapped` at one call. crc 0, len 2, the bytes 'a' 'b' at buf = 0x300000, the work area at w = 0x200000 with zlib's 256 table words in it, rsp = 0x7FF000 holding the return address 0x500000; one program whose code is the compiled crc32_z (lower3u, ilen15, base0 = 0x400000) followed by the wrapper's four parts placed at 0x100000, H and E derived from their sizes. |
| WW2 | No cell is read by evaluation through the table's 256 writes: the table by `putN_read`, the return address by `readN_writeN`. The code facts come from ONE placed list and `codeAt_left`/`codeAt_right`; the compiled program's addresses lie at or above base0 and the wrapper's below it. |
| WW3 | `crc32_wrapped_ab`: at that call, within 3503 + 302 · 2 steps, the machine runs (not stopped) at 0x500000 with rax = 0x9e83486d: zlib's crc32(0, "ab", 2), as `python3 -c "import zlib; print(hex(zlib.crc32(b'ab')))"` printed it at 14:5x, by the kernel's evaluation of `crc32Val` over the memory's two bytes. |
| WW4 | Standard axioms for every new theorem. |
| WW5 | 1 to 3 builds of WrapWit.lean, under 230 lines; footprint under 12 GB (its largest decision is the compiled program's size, as in FnClosedCv). The size is stated as a bound only (`< 2 ^ 40`, true by a margin of about 2^22): no control touches it. |

Controls, in one elaboration of a second file that imports the built witness, each in its own namespace, each one error:
| id | the change | must fail in |
|---|---|---|
| WW-R1 | WX4 at the closed call: buf at w + 4504, inside the work area | `BufApart` by `decide +kernel` |
| WW-R2 | the value claimed for "ab" is crc32("ba") = 0x2ca74a14 (Python's zlib) | `crc32Val` by `decide +kernel` |
| WW-R3 | the caller's table one word high (at w + 8) | the premise's entry 1, `(rd mem (w + 8)).toInt` = table[1], by `decide +kernel` |

What would show this wrong: a premise that no closed call can meet (the theorem is vacuous); a premise met only by a state that a C caller cannot set up (then it is a premise the caller must be told, as WR's last line says); a control that fails for a reason other than its meaning, or fails twice.

## Addendum 2 (300th head, 2026-12-19 16:3x PST): the Lean forms of WX3 and WX4, pinned before their run
`tools/mk_wrap_reds.py` writes `Brownfield/WrapReds.lean` (494 lines): copies of the bodies of WrapEpi.lean and WrapRep.lean, each in a namespace nested in Brownfield.WR, so that their own names shadow the originals. One elaboration. The line numbers below are the generator's own output for that file.
| id | the copy and its change | must fail in |
|---|---|---|
| WX0e, WX0r | WrapEpi.lean and WrapRep.lean unchanged | nothing |
| WX3 | WrapEpi.lean: the epilogue loads r12 from [r14 + 8], a cell of the function's own operand buffer, in place of its save slot [rbx + 48]; `epiLd_regs` says the same, so that it still holds | `epi_run` only: one error, line 354 (`have g12`, r12 is the saved one) |
| WX4 | WrapRep.lean: `BufApart` without its second half (the bytes of buf below w or above the copy), `∧ True` in its place | `read_mem3` only: one error on each of its three `read_putN_far` lines, 396, 397 and 398 (a byte of buf apart from each block below the copy); `rep_final` does not fail (it needs the apartness only through `read_mem3`) |
So the build: EXIT=1, exactly 4 errors, at lines 354, 396, 397 and 398, none a limit. WX1 and WX2 are not in this file: each needs a step lemma that the wrapper does not have yet (DESIGN-WRAPPER-CODE.md's notes).

## Addendum 3 (301st head, 2026-12-19 16:5x PST): the Lean form of WX2, pinned before its run
Before this pin, a library lemma, not a control: `Brownfield/WrapLdS.lean`, `stepP_ldbS` (`movsx r, byte [b + i]`: x86lean's `step_movx_memsrc .sign`,
the register gets `Value.sext .b` of the byte) and `sext_cell_iff` (for n < 256, the sign-extended byte n equals its zero extension, `cellOf`'s form,
exactly when n < 128; `decide +kernel`): bf-1193 EXIT=0, 0 errors, standard axioms (bf-1192: a parse error, a structure instance on two lines).
`tools/mk_wrap_reds.py Brownfield/WrapReds2.lean WX0l WX2` writes 291 lines: two copies of the body of WrapLoop.lean, in namespaces nested in
Brownfield.WR, in a file that imports WrapLdS. The generator with no names still writes addendum 2's file byte for byte (cmp against WrapReds.lean).
One elaboration. The line numbers are the generator's own output.
| id | the copy and its change | must fail in |
|---|---|---|
| WX0l | WrapLoop.lean unchanged | nothing |
| WX2 | WrapLoop.lean: the loop's byte load `ldbI` is `movsx` (`.movx .sign`); `stepP_ldbI` (line 163) says that the register gets `Value.sext .b` of the byte and is proved as `stepP_ldbS` is, so it holds | `copy_loop` only: one error, line 269, the `exact putN_read_byte …` that ends `have r8v` (line 265: the register after the load is the cell `cellOf m0 src j`, the zero extension). The rewrites above it (lines 266 and 267) go through; the goal left is `Value.sext .b (((putN …) j).read (src + j)).setWidth 64) = (m0.read (src + j)).setWidth 64`; `congr 1` (268) cannot split a sign extension from a zero extension and leaves it as it is, so `exact` meets a type mismatch: an equation of bytes offered for an equation of words. By `sext_cell_iff` that equation holds exactly for the bytes below 128: the copying lemma fails for a byte above 127 |
So the build: EXIT=1, exactly 1 error, at line 269, a type mismatch, none a limit. `have mem6` and the rest of `copy_loop` do not fail (they use
`r8v` as it is stated).
What would show this wrong: an error at 163 (the sign-extending step lemma does not hold in the copy); an error at 266 or 267 (a rewrite that no
longer matches: a red by shape, not by meaning); an error at 268; a second error; a limit (a timeout or a recursion depth). As machine code (WR6),
WX2 has no form yet.

## Addendum 4 (301st head, 2026-12-19 17:0x PST): the Lean form of WX1, pinned before its run
The form (DESIGN-WRAPPER-CODE.md's note): x86 has no compare one lower, so a loop that stops one byte early takes one instruction more. After ENV's
length word is stored (so ENV still says len), the prologue sets `rdx := rdx - 1` (`lea rdx, [rdx + 2^64 - 1]`); the loop, unchanged, then copies
len - 1 bytes, and the tail writes the zero cell at index len - 1, over the last byte's place. `copy_loop` is GENERIC in its bound (it copies as
many bytes as rdx says), so it cannot fail; the row's "the copying lemma" is read as the place where `wrap_run` gives `copy_loop` its bound, n = len.
`tools/mk_wrap_reds.py Brownfield/WrapReds3.lean WX0s WX1` writes 278 lines, in a file that imports Brownfield.WrapRun: each copy is `proSet`,
`proL` and `pro_set` of WrapPro.lean (the rest of WrapPro is the library's, so the memory forms of WrapMem and WrapRep match by name) and the whole
body of WrapRun.lean, in one namespace nested in Brownfield.WR. The generator still writes addendum 2's and addendum 3's files byte for byte (cmp
against WrapReds.lean and WrapReds2.lean); open_census.py: 0 findings. One elaboration. The line numbers are the generator's own output.
| id | the copy and its change | must fail in |
|---|---|---|
| WX0s | unchanged | nothing |
| WX1 | `proSet` (line 146): `.lea .rdx .rdx (BitVec.ofNat 64 18446744073709551615)` after `.st .r12 (slot 5) .rdx`; `pro_set` (155) says that rdx after the prologue is `s.regs.get .rdx + BitVec.ofNat 64 18446744073709551615`, so it still holds | `wrap_run` only: one error, line 243, `have s1rdx` (rdx after the prologue is len, the bound that `copy_loop` is given at 261): its three rewrites go through and leave `BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 n`, len - 1 = len, which no rfl closes: "unsolved goals" |
So the build: EXIT=1, exactly 1 error, at line 243, "unsolved goals", none a limit. `pro_set` of WX1 does not fail; nothing after 243 fails (the
application of `copy_loop` at 261, the tail and the memory use `s1rdx` as it is stated).
What would show this wrong: an error at 155 (the prologue's claim does not hold as stated: the copy, not the meaning); an error in WX0s (the slicing
of WrapPro breaks a name); a second error; an error at 261 or later; a limit. As machine code (WR6), WX1 has no form yet: the displacement is -1,
which fits the 8-bit form.

## Addendum 5 (301st head, 2026-12-19 17:0x PST): WX1 again, without the copy of `tail_call`; pinned before its run
**Addendum 4 is FALSIFIED** (bf-1195, EXIT=1, 6 errors, not 1). Its one predicted error fired, as pinned: line 243, "unsolved goals",
`⊢ BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 n`. But both copies of `tail_call`, which WX1 does not change, timed out at
`whnf` (200000 heartbeats; WX0s at its declaration, line 39; WX1 at line 203, the `rfl` that ends `have split`), and each `wrap_run` then met
"(kernel) unknown constant" for its `tail_call` (lines 76 and 212): an error in WX0s, and limits, both named in addendum 4 as what would show it
wrong. The cause, measured after the run: the library's own `tail_call` uses 199,826 of its 200,000 heartbeats in elaboration (bf-1196,
`tools/hb_profile.py --skip-kernel`, attempts/HbWrapRun.lean; `wrap_run` 5,177), so a copy of it under a longer name tips over the limit.
That 0.09 % margin is a finding about WrapRun.lean itself, recorded in DESIGN-WRAPPER-CODE.md.
The new form: `tools/mk_wrap_reds.py Brownfield/WrapReds4.lean WX0w WX1w` writes 198 lines. Each copy is `proSet`, `proL` and `pro_set` of
WrapPro.lean and, of WrapRun.lean, `wrap_run` alone: `tailL`, `tail_call` and `putN_zero` are the library's. The change in WX1w is addendum 4's,
the same two replacements. The generator still writes the files of addenda 2, 3 and 4 byte for byte; open_census.py: 0 findings.
| id | the copy and its change | must fail in |
|---|---|---|
| WX0w | unchanged | nothing |
| WX1w | `proSet` (line 106): `lea rdx, [rdx + 2^64 - 1]` after ENV's length word; `pro_set` (115) says so | `wrap_run` only: one error, line 163, `have s1rdx`: "unsolved goals", `⊢ BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 n` (len - 1 = len), the bound that `copy_loop` is given at 181 |
So the build: EXIT=1, exactly 1 error, at line 163, none a limit. Both `pro_set` copies held in bf-1195 already (no error at 19 or 155 there).
What would show this wrong: any error in WX0w; an error at 115 or at 181 and after; a second error; a limit.

## Addendum 6 (301st head, 2026-12-19 17:1x PST): WR6, the wrapper as bytes, and WX1 to WX4 as bytes; pinned before any byte of the wrapper exists
**The pieces.** `s4/EmitWrap.lean` prints the wrapper's four parts (`proL`, `copyLoop H E`, `tailL` and `callA base`, `epiL` and `ret`: the list of
WrapWit's `wxL`) placed by `S3.asm C A` with C = `ctxOfU ilen cvFnT cvFnP base`, the context of `crc32_wrapped`: base = 0x200000000000 (the committed
program image's address, row 997), A = base - 0x10000, below it as in the witness, H and E from the sizes, `ilen` from the assembler's lengths (the
committed table and the wrapper's texts, two passes). `asm.py` makes the bytes; `decode.c` (XED) reads them back. `s4/run_wrap.c` maps the
committed image at base and the wrapper at A, and calls the wrapper on each of crc_test.py's 693 inputs, each call in a child: (a) through a C
prototype, `uint64_t (*)(uint64_t crc, const unsigned char *buf, size_t len, uint64_t *work)` at A, so that clang makes the call; (b) through an
assembler trampoline that puts six values into rbx, rbp, r12 to r15, calls, and records them and rsp after the return. The work area and the buffer
are mapped per call with a page of no access after each; the table is in the work area's first 2048 bytes.
| id | prediction |
|---|---|
| WB1 | The wrapper is 49 instructions (proL 28, the loop 6, the tail 3, the call 1, the epilogue 10, ret 1); XED decodes its bytes to Lean's instructions, 49 of 49, compared with Lean's `repr` |
| WB2 | Under the extended table, `S3.bytes C (S3.allCode C cvFnT cvFnP)` is the committed image's size: the program is laid out as before, so image/crc32_z_fn.P.bin is the program of C |
| WB3 | (a) zlib's value on 693 of 693 |
| WB4 | (b) rbx, rbp, r12 to r15 the caller's and rsp as before the call, on 693 of 693, with (a)'s value |
| WB5 | The caller's buffer and the table unchanged on 693 of 693 (measured: WR4, nothing proves it) |
| WB6 | No run ends by a signal or without returning: a work area of 4504 + 8 (len + 1) bytes is room enough (CB4: 1,104 bytes of ENV and 40 of STACK; the work area has 2,064 and 120) |
The controls as bytes, from the same printer with one change each (`S4_MUT`), and WX4 from the caller; every count derived by `s4/wrap_predict.py`
from the inputs, before any run:
| id | the change | predicted |
|---|---|---|
| WBX1 | WX1's: `lea rdx, [rdx - 1]` after ENV's length word | the 12 runs of length 0 end by a signal (the loop never meets its bound); the 681 others give crc32(buf[:-1] + b'\0'), not zlib's on 558, zlib's on 123 |
| WBX2 | WX2's: `movsx` in the loop | **zlib's value on 693 of 693**, the 438 runs with a byte above 127 included, registers and buffer kept: every use of a loaded byte in the term is an `xor` then an `and 255` (TL_crc32_cv.lean: 9 `.zext .p8_64`, 10 `.bin .and .w64`), so the high bits of a sign-extended cell never reach the answer. **The row's "as bytes, the random buffers" is predicted FALSE:** this control is caught by the proof (bf-1194) and not by the bytes |
| WBX3 | WX3's: r12 from [r14 + 8] | zlib's value on 693 of 693; r12 not the caller's on 693 of 693 by (b); the other five and rsp kept |
| WBX4 | WX4: the caller puts buf at w + 4504, the cells' first byte (the wrapper unchanged) | crc32(buf[:1] + zeros) on 693 of 693 (cell k is written over bytes 8k to 8k + 7 of buf before byte k is read), not zlib's on 552; the caller's buffer changed on 552 |
Each control's image decodes by XED to its own Lean listing (WX1's: 50 instructions). What would show this wrong: a run of the wrapper that is not
zlib's, a register not kept, a signal; a control count other than the derived one; WB2 false (then the program image is not C's).

## Erratum to addendum 5's account of bf-1195 (301st head, after a non-author read of row 1000, finding 5; the pins above are not edited)
bf-1195 has six errors, not the five that addendum 5 names: also `WrapReds3.lean:175:0`, WX1's copy of `tail_call` timing out at its declaration.
The verdicts do not change: addendum 4 FALSIFIED, addendum 5 held (bf-1197). And WBX2's mechanism (addendum 6) is cut at the first mask, not the
second: each load is followed at once by `.ofInt .w8`, which S3 compiles as `and rdx, rcx` with rcx = 255 (s4/RESULTS-S4-WRAP.md).
