# DESIGN: the wrapper's code and the order of its proof (rows 1000 and 1001; PREDICTIONS-WRAPPER is pinned, this page is not)

Written 2026-12-19 by the 297th head, after steps 2 (WrapLoop.lean), the store (WrapStore.lean) and the work area (WrapLay.lean) were green. What is left, in order.

## The code, one list of `AI` placed at A
System V at entry: rdi = crc, rsi = buf, rdx = len, rcx = w (the work area, `WrapLay.lean`), rsp = the caller's, [rsp] its return address.
| part | instructions | what it leaves |
|---|---|---|
| saves | `lea r8, [rcx + 2080]`; `st r8 (slot k) r` for rbx, rbp, r12, r13, r14, r15, rsp (k = 0 … 6) | `putN fsav (w + 2080) m0 7` |
| control block | `lea rbx, [rcx + 2048]`; `lea r10, [rcx + 2064]`; `lea r8, [rcx + 2264]`; `st r10 (slot 0) r8`; `lea r8, [rcx + 4376]`; `st r10 (slot 1) r8` | rbx = cb, [cb + 16] = envLo, [cb + 24] = stkLo |
| registers | `lea r14, [rcx + 2136]`; `lea r12, [rcx + 4328]` | r14 = buf, r12 = env0 |
| ENV | `st r12 (slot 0) rcx`; `movi r8 256`; `st r12 (slot 1) r8`; `lea r9, [rcx + 4504]`; `st r12 (slot 2) r9`; `lea r8, [rdx + 1]`; `st r12 (slot 3) r8`; `st r12 (slot 4) rdi`; `st r12 (slot 5) rdx` | the six words of `crc32_x86_fn`'s `DriverCall`: scaleLay g, 256, scaleLay b, len + 1, crc, len |
| copy | `movi rax 0`; `copyLoop H E` (WrapLoop.lean); at E: `movi r8 0`; `stI` | cells 0 … len − 1 the bytes, cell len 0 (Lb = len + 1, so that a region of 0 bytes still has a cell: `Store.WF` wants n > 0) |
| call | `lea rsp, [rcx + 4504]`; `callA base` | rsp = rsp0, [rsp0] = X, rip = base: `DriverCall` |
| epilogue at X | `ld rax r14 0`; `ld r k rbx (32 + 8 k)` for rbp, r12, r13, r14, r15, rsp, then rbx; `ret` | rax = the CRC; the six callee-saved and rsp as at entry |

The address of every `st` is `base + slot k`, `putN`'s own form, so the memory after each block is a `putN` and Behind.lean's `putN_over` and `putN_read` read it.

## The proof, in order
1. `execL`: one function for the straight-line forms (st, ld, movi, lea, stI); `runP p l.length s = execL l s` from `CodeAt`, by induction; a `lea r, [b + d]` step lemma beside `stepP_ldbI`.
2. The state after the prologue: registers by `Regs.get_set_*`; memory as three `putN` blocks; then `copy_loop`, the zero cell, the push.
3. `DriverCall (wlay …) ρ₀ (scaleMem (wst …)) s`: `Rep` cell by cell: the table unchanged (`putN_over`, every block apart from [w, w + 2048)); the saves by `putN_read`; the copy by `putN_read` and the zero cell. The bytes of buf must lie apart from the work area: a premise (WX4).
4. The composition for a program that contains the compiled one, for crc32: `crc32_x86_fn`'s proof with `PA.compile_x86_steps_in` in place of `compile_x86_noovf_fn`, and `cv_value_typed`'s frame (σ' = σq ⊎ σf) for the saved cells at the end.
5. The epilogue: `R3 (.done ws, m')` gives rip = X, rsp = rsp0 + 8, r14 = buf, rbx = cb, `WordsAt buf ws`, `Rep m' mem live`; `MemRel` of σ' gives the saved cells; nine steps and `ret`.
6. `crc32_wrapped` (WR3), then the controls WX1 to WX4 in one elaboration, then the bytes (WR6).

## Done (297th head): steps 1 to 3

WrapExec.lean (execL, run_execL), WrapPro.lean (the prologue), WrapMem.lean and WrapRep.lean (`rep_final`), WrapRun.lean (`wrap_run`: entry to base), WrapDriver.lean (`driver_of`: DriverCall). The code is as in the table but for two details: the constants are written `BitVec.ofNat 64 c` (an OfNat literal does not match `add_toNat`), and the tail is `tailL` = movi r8 0; stIdx; lea rsp, [rcx + 4504]. Next: step 4.
