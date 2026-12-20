# RESULTS — the wrapper of `crc32_wrapped` as bytes, called from C (STATUS-vir row 1000, WR6)

The predictions are PREDICTIONS-WRAPPER.md addendum 6, pinned at 5d423444 before any byte of the wrapper existed. This page scores them. Nothing proved
is edited. One run, `s4-wrap.sh wrap-001` (logs/wrap-001.log), on an Apple-silicon Mac under Rosetta 2.

**In one line:** the wrapper that `crc32_wrapped` is about, 49 instructions and 238 bytes placed below the program of `crc32_x86_fn`, is called from a
C program through a C prototype on the 693 inputs of row 986, and on 693 of 693 it returns zlib's CRC-32 with rbx, rbp, r12 to r15 and rsp kept.
It is crc32_z's path for a buffer that is not NULL: T's term drops zlib's `if (buf == Z_NULL) return 0;` (TL_crc32_cv.lean, "ASSUMED NON-NULL"),
so with buf NULL and len 0 the wrapper returns crc & 0xffffffff where zlib returns 0, and with len > 0 it reads address 0 (a non-author read of
row 1000, finding 1, measured there: crc 1 gives 0x1 against zlib's 0x0). None of the 693 runs passes NULL.

## The chain
| link | rests on |
|---|---|
| the wrapper's code: WrapWit's list `wxL`, placed by `S3.asm C A` in the context of `crc32_wrapped`, C = ctxOfU ilen cvFnT cvFnP base | **proved** for every placement that meets its code premises (`crc32_wrapped`, for every `ilen` with each length at least 1). At this run's parameters (base 0x200000000000, A = base - 0x10000, the table's `ilen`) no Lean term discharges those premises: they are met by construction (the same `S3.asm` and `ilen` print the listing) and checked by XED (WB1) and WB2 |
| `ilen`: the assembler's lengths, two passes (lengths-crc-fn.tsv and lengths-wrap.tsv; three texts in both, equal) | clang's assembler; the lengths are inputs of the theorem, not claims |
| the listing to bytes | decoded by Intel XED: 49 of 49 instructions are the ones that Lean prints, compared with Lean's `repr` |
| the bytes on a processor, called from C | **tested here**, 693 calls, under Rosetta 2 |

## The predictions, scored
| id | verdict | measured |
|---|---|---|
| WB1 | **HOLDS** | 49 instructions, 238 bytes at 0x1fffffff0000; XED 49 of 49 (and the controls' images: 50 of 50, 49 of 49, 49 of 49). `compare.py` gained one form, `movx`; a cross-compare of WX2's and WX3's listings with the wrapper's bytes differs in exactly the one instruction each (logs/wrap-002-detail.log) |
| WB2 | **HOLDS** | `bytes C (allCode C cvFnT cvFnP)` = 14,117 under the extended table, the committed image/crc32_z_fn.P.bin's size (sha256/16 e1d3c7c5420c1158) |
| WB3 | **HOLDS** | through `uint64_t (*)(uint64_t, const unsigned char *, size_t, uint64_t *)` at the wrapper's address, a call that clang makes: zlib's value on 693 of 693. WR6's "through its own symbol" is met only so far: a function pointer at a fixed address, no linker symbol (finding 8) |
| WB4 | **HOLDS** | through wrap_call.s: the six callee-saved registers and rsp kept, and (a)'s value, on 693 of 693 |
| WB5 | **HOLDS** | the caller's buffer and the table unchanged on 693 of 693 (measured, not proved: WR4) |
| WB6 | **HOLDS** | 693 of 693 returned; the million bytes in 88 ms, the call and its child together |

## The controls as bytes
| id | the change | verdict | measured |
|---|---|---|---|
| WBX1 | `lea rdx, [rdx - 1]` after ENV's length word | **HOLDS** | length 0: SIGBUS on 12 of 12 (the loop runs into the page of no access after the work area); crc32(buf[:-1] + 0) on 681 of 681, not zlib's on 558 |
| WBX2 | `movsx` in the loop | **HOLDS** | zlib's value, registers and buffer kept, on 693 of 693, the 438 runs with a byte above 127 included. **So the row's "as bytes, the random buffers" is false:** each of the term's nine loads is cut to its byte at once (`.m (.ofInt .w8)`, which S3 compiles as `ld rdx` and `zx 8`, that is `mov rcx, 255; and rdx, rcx`: s3/S3/Lower3.lean:207-208, 306), before the `xor` and the `and 255` that the pin named. Under WX2 `crc32_wrapped`'s conclusion would still be true; bf-1194's red is the proof's cell invariant (`cellOf`, the zero extension). This control is seen by the proof and by no run |
| WBX3 | r12 from [r14 + 8] | **FALSIFIED** | pinned: zlib's value on 693, r12 seen only by wrap_call.s. Measured: the 12 runs of length 0 as pinned (r12 = 8, the other five kept); the 681 others DIED by SIGSEGV after (a) had returned zlib's value: clang keeps `buf` in r12 across the call (it passes r12 as the second argument and hands it to `memcmp` after the call), so the wrapper's r12 of 8 faults in the caller's own code. The control is caught on 693 of 693, 681 of them by the C caller itself; the prediction missed that the caller uses the register. The deaths, (a)'s values and the caller's code: logs/wrap-002-detail.log |
| WBX4 | buf at w + 4504, over the cells (the caller's change) | **HOLDS** | crc32(buf[:1] + zeros) on 693 of 693, not zlib's on 552; the caller's buffer changed on 552 |

## What this does not show
Any other C compiler, flags or caller; a processor other than Rosetta 2's (row 968's Actions job ran the program on an AMD EPYC, not this wrapper);
inputs beyond the 693; that the buffer is unchanged for every input (WR4, not proved). The calls in (a) and (b) are the same code with different
callers; a fault after the return is the caller's. A NULL buffer (above). A signal: the wrapper runs the compiled code on a 128-byte stack inside
the caller's work area (STACK is [w + 4376, w + 4504); the tail sets rsp to w + 4504 and the call pushes), so a signal handled on that thread during the call would push its frame into ENV;
neither the model (no signals) nor the runs exercise it (finding 9). A linker symbol: the runs call a fixed address.
