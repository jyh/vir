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

## Step 4 done (298th head)
`crc32_x86_in` (WrapIn.lean, written by tools/mk_wrap_in.py from `crc32_x86_fn_steps` by replacement; bf-1173, green at the first build): the compiled crc32_z inside a program that contains it, within 3458 + 296 len steps, with the final store's memory (`Layout`, `MemRel`, the same regions) and its frame (the final store is σq ⊎ σf, both regions intact in σq).

## Step 5: what the table above cannot do, and the change (298th head)
**The `ret` of the epilogue reads the caller's return address at [rsp_entry], a cell in no store.** After the compiled run, what is known of memory is `Rep m' mem live` (R3's `Common`) and, through `MemRel`, the cells of the final store σq ⊎ σf. Nothing proves that the compiled program leaves any other cell as it was: there is no statement of what a run writes (the same gap as WR4 for the bytes of buf). So `ret` would jump to a value that nothing ties to the caller's. The seven saved registers are safe because the save area is σf, a region of the store.
**The change: save the return address too, and write it back before `ret`.** The prologue starts with `ld r9 rsp 0` and stores eight registers (savReg 7 = r9); the save area is 8 cells, [w + 2080, w + 2144); the buffer moves to w + 2144 with `bufN` 15 (crc32_z's program needs 13 words of it, main and table: a probe, `#eval S3.needW`, 298th head). The epilogue: `ld rax r14 0`; the six registers and rsp from [rbx + 32 + 8 k]; `ld r8 rbx (32 + 56)` (the return address); `st rsp 0 r8`; rbx last; `ret`, which reads the cell just written. Every constant else stays: env, stack, bB.
**What it costs:** WrapPro (one `ld` and one `st` more, `fsW` over the registers after the `ld`), WrapLay (`fB` 8 cells, buf 2144, bufN 15), and the constant 2136 in WrapDriver and WrapRun. ~~The theorem then also says that the cell at rsp_entry holds the return address at the end (the same value as at entry).~~ CORRECTED (301st head, a non-author read of row 1000, finding 2): it does not. `crc32_wrapped` has no conjunct about memory after the run; the epilogue writes the saved return address back to [rsp_entry] so that `ret` reads it, and the theorem gives rip = that address, nothing about the cell.
Rejected: a premise that the compiled run leaves [rsp_entry] alone (not checkable by a caller); a theorem whose rip is "what [rsp_entry] holds at the end" (true and empty); a statement of what a run writes (a campaign of its own, the one WR4 names).
**Done (298th head):** the change, 8e14ff93 (bf-1174, green at the first build: `proLd`, `rS`, `pro_save` over eight cells; WrapLay, WrapRep, WrapRun, WrapDriver), and the epilogue, 13866c58 (WrapEpi.lean, bf-1184: `epiL`, `epi_run`: from any state at X with rbx = cb and the eight saved words at cb + 32 + 8 k, after `epiL` and `ret` the machine runs at the saved return address, rsp = saved rsp + 8, rax = [r14], rbx, rbp, r12 to r15 the saved ones). Its proof reads the state after `ret` field by field (`ret_stopped`, `ret_rip`, `ret_rsp`, `ret_get`); matching a projection of that state against `execL C epiL s` timed out in the elaborator and then in the kernel (bf-1175 to -1183).
**Left of step 5: the composition.** From `crc32_x86_in`'s final state (R3 `(.done ws, m')`: rip = ret0 = X, rbx = cb, r14 = buf, `WordsAt buf ws`, `Rep m' mem live`; `MemRel scaleLay σ' m'` with σ' = σq ⊎ σf, σf the save region of `wst` holding `fsW (rS s0) w`), give `epi_run` its premises: the eight words at cb + 32 + 8 k are `fsW`'s, through `Rep` (each is a live cell) and `MemRel` (σf's cells); rax = the CRC from `WordsAt` and `VRel`. Then step 6.

## Step 5's composition done (299th head)
WrapDone.lean (625357b7, bf-1185, green at the first build, standard axioms): `sav_cells` (the eight words at cb + 32 + 8 k are `regs`' saved registers, for any final state of a compiled run for `wlay` whose word memory holds σq ⊎ σf with σf = `regSt (fB w) 8 (fsW regs w)`, disjoint); `crc_word` (a 64-bit value's one word at buf); `wrap_done` (after `epiL` and `ret`: rip = the saved r9, rsp = the saved rsp + 8, rax = the value, rbx, rbp, r12 to r15 the saved ones; premises: `WorkOk`, the R3 state, `MemRel` and the disjointness of `crc32_x86_in`'s conclusion, the code at X, and `canonical` of the saved r9).
**Step 6, what is left:** `crc32_wrapped`: `wrap_run` (entry to base) → `driver_of` (DriverCall for `wlay`, `wst`) → `crc32_x86_in` with σ = regSt bB ⊎ regSt gB and σf = regSt fB 8 (fsW (rS s0) w) (`st3_sep` for hP and hd, `wst_wf`, `wst_placed`, CellsInR of `wst`, the lookups by `st3_R`, `hlive` by `wlay`'s own live set) → `wrap_done` with regs = `rS s0`, whose r9 is the caller's return address. Then WX1 to WX4 and the bytes.
**Step 6's theorem done (299th head):** WrapCrc.lean, bf-1187 EXIT=0, standard axioms (bf-1186 red: `by_kernel` takes only an equation, and the first half
of `st3_sep` left the third region's contents unassigned). `crc32_wrapped`: within 3503 + 302 len steps (WR3's b at most 310: 302), the machine runs at the
caller's return address with rsp 8 higher, rax = `crc32Val crc (fbW s0.mem buf w n) (bB w) n`, rbx, rbp, r12 to r15 as at entry; premises: the code in
place (the wrapper's four parts, the compiled program by `hsub`), `WorkOk`, `BufApart`, zlib's table in the first 2048 bytes of w, the return address
canonical. Nothing about memory after the run (WR4). **OWED before any claim of it:** a closed witness (one program and one state that meet every premise:
a seat card), then WX1 to WX4, then the bytes (WR6).
**Notes for WX1 to WX4 (299th head; their design is not done, and the code changed after the pin, so re-read PREDICTIONS-WRAPPER before scoring).** Each control
must red where the pin says, by meaning, not at the first rewrite that no longer matches (two seat cards on mutants).
WX1 (stops one byte early): the loop's present shapes cannot express it without a new instruction, which changes the proof's structure; a semantic form is
needed (for instance the bound compared one lower, with its step lemma). WX2 (`movsx`): a sign-extending step lemma beside `stepP_ldbI`, so that the red is
`copy_loop`'s cell, for a byte above 127, not the rewrite. WX3 (r12 from a buffer cell): mutate `epiLd` and `epiLd_regs` together, so the red is in
`epi_run`'s r12 = the saved one. WX4 (work area over buf): without `BufApart`, the red is in `read_mem3` / `rep_final`.

## The closed witness done (300th head; PREDICTIONS-WRAPPER addendum 1, pinned at f5e66957)
WrapWit.lean, bf-1188 EXIT=0 at the first build (0 errors in both orders; the file 6.7 s). `crc32_wrapped_at` is `crc32_wrapped` applied to closed
arguments, its type inferred, no premise left: crc 0, len 2, 'a' 'b' at buf = 0x300000, zlib's table at w = 0x200000, the return address 0x500000 at
rsp = 0x7FF000; the program is the compiled crc32_z (lower3u, ilen15, base0) and then the wrapper's four parts as ONE list placed at 0x100000
(`wxL`), H and E from their sizes. The code facts are `codeAt_left`/`codeAt_right` of one `wxCode`, which holds because the compiled program's
addresses lie at or above base0 (`wx_asm_ge`, `wxLow_ne`) and the wrapper's below. `crc32_wrapped_ab`: at that call, within 3503 + 302 · 2 steps,
the machine runs at 0x500000 with rax = 0x9e83486d, zlib's crc32(0, "ab", 2) as Python's zlib printed it (`wx_val`, by the kernel over the memory's
two bytes). Scored: WW1 to WW4 hold (axioms: `crc32_wrapped_at` and `crc32_wrapped_ab` the three standard ones, `wx_val` propext and Quot.sound).
WW5: one build (held); 235 lines by `wc -l`, not under 230 (FALSIFIED); bf-1188's footprint UNMEASURED (I started the guard with a log name that was not
the build's, so it never ended and its output went nowhere; it was stopped by pid after the build).
Controls (WrapWitReds.lean, one elaboration): bf-1189 EXIT=1 with exactly 3 errors, at r1, r2 and r3, but r3's error text did not print (the pretty
printer's recursion depth), so it was not readable as a red by meaning; with `maxRecDepth` set on r3 only, bf-1190 EXIT=1, exactly 3 errors at lines
10, 16 and 25, each `decide` proving its proposition false: buf inside the work area (WW-R1), crc32("ba") claimed for "ab" (WW-R2), the table one
word high (WW-R3). Footprint 0.67 and 0.70 GB. One warning: `crc32_wrapped_at` is a `def` of a proposition (the pattern of X86WitCrReaches.lean).
What it does not show: a caller with any other bytes, length or addresses; WR4 (the bytes of buf after the run) stays a limit. Next: WX1 to WX4, then WR6.

## WX3 and WX4 in Lean done (300th head; PREDICTIONS-WRAPPER addendum 2, pinned at c168664c)
`tools/mk_wrap_reds.py` → `Brownfield/WrapReds.lean`; bf-1191 EXIT=1 with exactly the 4 errors pinned, none a limit (footprint 0.41 GB). WX0e and WX0r,
the unchanged copies, are green. WX3 (r12 from [r14 + 8]): one error, line 354, in `epi_run`: the rewrite to the saved slot finds no `s.regs.get .rbx` in
`rd s.mem (s.regs.get .r14 + 8#64) = sv 2`; the register's value is the buffer's cell, and nothing ties it to the caller's. WX4 (`BufApart` without its
apartness): three errors, lines 396 to 398, in `read_mem3`, each omega failing to set a byte of buf apart from a block below the copy; `rep_final`
does not fail. As machine code (WR6), the two have no form yet.
**Left of the controls: WX1 and WX2**, each needing a step lemma the wrapper lacks. WX2 (`movsx`): x86lean's sign-extending load as a step lemma beside
`stepP_ldbI`, a copy of WrapLoop.lean with `ldbI`'s `.zero` as `.sign` and that lemma, so that the red is `copy_loop`'s cell (`cellOf` is the zero
extension). WX1 (one byte early): a form that changes no proof's structure is the prologue's length word `lea r8, [rdx + 1]` and the loop's bound; the
cheapest semantic form is the loop's compare against r8 = len − 1 written by one more prologue instruction, which changes `proL`'s length (28 → 29) and
every count that uses it; design it before pinning.

## WX2 in Lean done (301st head; PREDICTIONS-WRAPPER addendum 3, pinned at 9cacf17a)
First a library lemma, WrapLdS.lean: `stepP_ldbS` (`movsx r, byte [b + i]`; the register gets `Value.sext .b` of the byte) and `sext_cell_iff`
(the sign-extended byte n equals its zero extension exactly when n < 128); bf-1193 EXIT=0, standard axioms. Then
`tools/mk_wrap_reds.py Brownfield/WrapReds2.lean WX0l WX2` (copies chosen by name; with no names it still writes WrapReds.lean byte for byte):
bf-1194 EXIT=1 with exactly the 1 error pinned, line 269, a type mismatch, none a limit. WX0l, the unchanged copy, is green (linter warnings only).
The error's expected type is the pinned goal: `Value.sext Size.b (BitVec.setWidth 64 ((putN (cellOf m0 src) dst m0 j).read (src + j))) =
BitVec.setWidth 64 (m0.read (src + j))`, which `congr 1` left whole; the step lemma at 163 and the rewrites at 266 and 267 did not fail. By
`sext_cell_iff`, that equation holds exactly for the bytes below 128: `copy_loop` fails, for a byte above 127, where the register after the load
is claimed to be the cell. Footprint UNMEASURED (a foreground build of seconds; no guard was run). As machine code (WR6), WX2 has no form yet.
**Left of the controls: WX1** (design first: the loop's bound one lower changes `proL`'s length and every count that uses it).

## WX1 in Lean done (301st head; PREDICTIONS-WRAPPER addendum 4 FALSIFIED, addendum 5 held, pinned at efaad066)
The form: after ENV's length word, the prologue sets `rdx := rdx - 1` (`lea rdx, [rdx + 2^64 - 1]`; x86 has no compare one lower), so the
unchanged loop copies len - 1 bytes and the tail's zero cell lands on the last byte's place. `copy_loop` is generic in its bound, so the red is
where `wrap_run` gives it n = len. Addendum 4 (bf-1195): the pinned error fired (line 243), but both copies of `tail_call`, unchanged, timed out
at `whnf`: FALSIFIED. (Six errors: 243 as pinned; `whnf` timeouts at 39 and 175, each copy's `tail_call` at its declaration, and at 203, WX1's
`rfl` in `have split`; and "(kernel) unknown constant" for each `tail_call` at 76 and 212. Addendum 5 and this page named five until a non-author
read, finding 5, found 175.) Addendum 5 copies `proSet`, `proL`, `pro_set` and `wrap_run` only (`tools/mk_wrap_reds.py Brownfield/WrapReds4.lean WX0w
WX1w`): bf-1197 EXIT=1 with exactly the 1 error pinned, line 163, `have s1rdx`, "unsolved goals" `⊢ BitVec.ofNat 64 n +
18446744073709551615#64 = BitVec.ofNat 64 n`, none a limit; WX0w green (the `<;>` linter only). So the four Lean controls WX1 to WX4 have each
failed where their pins say, and each unchanged copy is green.
**A finding about WrapRun.lean (bf-1196):** `tail_call` uses 199,826 of its 200,000 heartbeats in elaboration (`tools/hb_profile.py
--skip-kernel`; `wrap_run` 5,177, `putN_zero` 18). It builds green, but a copy of it under a longer name does not, and a toolchain or mathlib
change of 0.1 % would break the library itself. The heavy step is not located yet (bf-1195 reported one copy at its declaration, the other at
the `rfl` that ends `have split`). Not changed here: a change to a proved file is its own row.
**Left of row 1000: WR6**, the bytes: the wrapper as machine code, called from C through its own symbol on the 693 inputs of row 986, zlib's
value on each and the callee-saved registers kept; and WX1 to WX4 as bytes (WX2: the random buffers; WX1: the runs).

## WR6 done, and the table WR1 to WR6 scored (301st head; a non-author read of row 1000 at f37bdf95: HOLDS WITH CORRECTIONS)
WR6 (addendum 6, pinned at 5d423444): s4/RESULTS-S4-WRAP.md. "Through its own symbol" above is met only as a function pointer at a fixed address
(no linker symbol; finding 8). The read (a seat brief) found no false theorem and nine corrections, all taken here
or on RESULTS-S4-WRAP.md: the NULL buffer (1), line 37's memory claim (2), three measurements without an artifact, now s4/logs/wrap-002-detail.log (3),
this table (4), bf-1195's sixth error (5), "proved" for the first link of the bytes (6), WBX2's first mask (7), the symbol (8), signals (9).
**The wrapper is crc32_z's path for a buffer that is not NULL.** T's term drops zlib's `if (buf == Z_NULL) return 0;` (TL_crc32_cv.lean: "ASSUMED
NON-NULL"), and `BufApart 0 w 0` holds, so `crc32_wrapped` covers buf = 0 at len 0 with rax = crc & 0xffffffff, where zlib returns 0 (the reader
measured 0x1 against 0x0 at crc 1). At len > 0 its memory has no unmapped page, so it claims a CRC of what lies at address 0; the machine faults.
| id | verdict | by what |
|---|---|---|
| WR1 | **HOLDS IN PART** | the seven callee-saved registers came back through `MemRel` of the frame store, as predicted; but the return address, a cell in no store, needed an eighth save and its write-back (step 5), a case the row's "what would show it wrong" did not name |
| WR2 | **FALSE** | two step lemmas were missing, not one: the byte load (`stepP_ldbI`) and `lea r, [b + d]` (`stepP_leaD`, WrapExec.lean:16) |
| WR3 | **HOLDS** | `crc32_wrapped`, within 3503 + 302 len steps (b = 302, at most 310), standard axioms; met at a closed call (`crc32_wrapped_at`) |
| WR4 | **HOLDS, a limit as predicted** | nothing proves the buffer unchanged; the 693 runs found it unchanged (WB5) |
| WR5 | **FALSE** | 44 builds of the Wrap files before `crc32_wrapped` was green (bf-1144 to bf-1187), and 1,475 lines in the 13 library files by `wc -l`; predicted 6 to 12 and under 900 |
| WR6 | **HOLDS, but for the symbol** | 693 of 693 from C (WB3 to WB6), called through a C prototype at a fixed address |
