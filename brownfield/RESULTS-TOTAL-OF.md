# RESULTS: the compiled programs reach their answers (STATUS-vir row 991)

The predictions are `PREDICTIONS-TOTAL-OF.md`, with four addenda, each pinned before the Lean it speaks of was built. No file that existed before this row is edited.

**In one line:** 42 x86 theorems of this layer spoke of "every run of the source that returns", and allowed the program to stop out of room. Each has a form now
without either: given room for two small numbers, the compiled program reaches a state with its answer.

**What "answer" covers.** 12 of the 42, the ones named `…_out_reaches`, give the returned value and the cells afterwards: for three of them every buffer that the theorem speaks of, for nine the buffers that the function writes, and not its input (corrected 2026-12-19, after the read of row 995). The other 30, crc32_z's
among them, give the returned value and say nothing of memory. For the plain translations of sudo's loop that value is a constant, so those say little more than that the program returns.

## What changed in a statement
| | before (`crc32_x86`, S2B/X86Cv.lean:40) | now (`crc32_x86_reaches`, S2B/X86CvReaches.lean) |
|---|---|---|
| a run | for every run of the source that returns … | none is mentioned: the program returns, proved |
| the end | … the machine reaches a state with the CRC-32, **or** it stops out of room | the machine reaches a state with the CRC-32 |
| premises | the buffer, the table, the layout, the start state | the same, and room: 2,064 bytes of ENV and 56 of STACK, at every length |

"Reaches" is: there is a number of x86 steps after which the program is back at its caller's address with status DONE and the answer in the result buffer. A program that
loops for ever satisfied the old statement.

One program had a third gap. The theorems about the agent's fix of musl's `__dn_expand` assume that the reference function, which counts its own steps, ends
within them; for the fix of a hang that is the point in question. `dnM2_x86j_out_answers` has no such premise: that it ends is a theorem of the layer (`walkM2_ends`), and it is used here.

## How
1. **The source returns.** Row 862 had a total triple and a total twin of each proof rule, and used them for one program by rewriting the text of its proof. `totalise c`
   (`Brownfield/TotalOf.lean`, about 100 lines of Lean) does it for any proof: it takes the finished proof term, puts the total rule in place of each partial one, and gives the result to
   the kernel. Nothing in it is trusted: if a proof used that the triple is partial, the kernel refuses.
2. **The compiled source returns.** The term that the proof is about and the term that the compiler was given have one intermediate program; `halts_of_link` carries the return across.
3. **No program stops out of room.** The translator writes a C function as one loop of tail calls, so each call gives the room back. `roomy` (`Brownfield/RoomTail.lean`) is a
   Boolean on the compiled code: calls in tail position only, and no block needs more than E words of ENV and F frames. The kernel evaluates it, with the
   program's arguments left as variables. `roomy_noRes` turns it into "no state of any run, of any length, is out of room".
4. `tools/mk_total.py` writes the 41 statements from the old ones, byte for byte apart from the changes above. crc32_z's is by hand.

## The programs
28 programs, 42 theorems. "Plain" and "hardened" are two translations of the same C. E is in words of 8 bytes; the list is `tools/rooms.tsv`. The C is the project's own file for each
function, made from the published source and in places adapted: c-ares's whole function has `strlen`, `strcmp` and `memset` written as loops, and sudo's size loop uses tags for
pointers. The folders `object-*` have both.

| C function | translation and E |
|---|---|
| zlib `crc32_z` (byte at a time, the table as an argument) | plain 258 · hardened 392 |
| zlib `adler32_z` | plain 240 · hardened 413 |
| `strlcpy` | plain 50 · hardened 59 |
| musl `__dn_expand` v1.1.2; the same with an agent's fix of v1.1.1 | hardened 98; 89 |
| c-ares `ares_create_query`, whole (1.12.0) | hardened 194 |
| c-ares's name writer, 1.11.0 and 1.12.0; its size and its count, 1.11.0's count with an agent's fix | plain 18 to 46 · hardened 32 to 53 |
| sudo's unescape loop: the fix of 1.9.5p2, an agent's fix, 1.9.5p1 away from its bug, a mutant; and the loop with the size loop before it | plain 46 to 54 · hardened 53 to 74 |
| a toy sum and copy | plain 54 · hardened 144 |

Each holds on the domain of its old theorem, which is not widened. For sudo 1.9.5p1 that domain excludes the inputs of CVE-2021-3156.

## The predictions, scored
| id | verdict | measured |
|---|---|---|
| TO1 | HOLDS | one repair of the tool (its map); the control's own two lemmas took two more builds |
| TO2 | **FALSE** | 28 entries, not 26: it took two tactic macros for rules. Corrected, 26; with the four later twins, 30 |
| TO3 | **FALSE** | 11 declarations, not 12: there was no equation lemma in the proof |
| TO4 | HOLDS | |
| TO5 | HOLDS | the loop's partial triple with postcondition False is proved; `totalise` is refused; no constant is left. It is refused because that proof takes `Triple` apart, and a sound proof that does so is refused too; that no total triple holds of the loop is a theorem of its own, `spin_not_total` |
| TO6 | NOT MEASURED | bf-1070 was stopped by the footprint guard at 47 GB. Replaced by TO18 |
| TO7 | HOLDS | 7.7 seconds |
| TO8 | **FALSE** | four rules unfold `Triple`; my search looked for one spelling of it. Four twins by hand (`TripleHMore.lean`), then 30 of 30 |
| TO9, TO10 | HOLD | 31 halting theorems; 41 x86 theorems. Two repairs of the generator, as allowed |
| TO11 | HOLDS | 50 seconds for all 27 files in their last form, run bf-1084; the longest 25 |
| TO12 | HOLDS | two repairs |
| TO13 | **FALSE** in its range | E is 258, not 138 to 160: a static bound takes every block at its worst. F is 1. The kernel evaluates it with both arguments left as variables, as predicted |
| TO14, TO16 | HOLD | 28 of 28 |
| TO15, TO17 | HOLD | 42 theorems, run of record bf-1084, EXIT=0, propext, Classical.choice and Quot.sound. Two builds failed first (bf-1077, bf-1078), on one unification |
| TO18 | **FALSE** | stopped by the guard at 41 GB: the start memory was still read back by evaluation |
| TO19 | HOLDS | `crc32_x86_reachesCr`, run bf-1082, EXIT=0: 2.5 GB and 12 seconds, with the start memory read by one induction over the writes |

## One thing to know about Lean
When the kernel refuses a declaration, Lean keeps the name AS AN AXIOM, so that later lines do not fail too. A tool that catches the error and goes on leaves a false axiom behind. `totalise` puts the
environment back first, and the control checks that the name is unknown afterwards.

## Limits
- **No bound on the number of steps**, at the source or at the machine. *(Later on 2026-12-19: crc32_z has one, `RESULTS-STEPS-CRC32.md`.)* DEFLATE and the router have one, on a branch that is not published yet; the route there does not cover this layer's
  fixed-width operations.
- **The machine is the Lean model of x86-64.** Four of these programs have run as bytes (rows 986 and 987); that is a test.
- **One cell holds one byte:** each byte of a C buffer takes 8 bytes of the machine's memory, as in the old theorems.
- **Trusted, as before:** clang, at -O0, and the translator T from LLVM IR.
- **The premises are met at a closed call for crc32_z**, in this row, and for c-ares's size count, by the non-author reader. The old forms of the other theorems have their own closed calls; the two
  new premises, room, were not checked there.
- The premise that calls of `malloc` give a block of the size asked for, where a program has one, is the old theorem's.
- The total twin of a rule is proved by hand. `totalise` finds it by name and type, and the kernel checks each use.

**Build it again:** `./logged-build.sh NAME Brownfield.TotalOfControl Brownfield.S2B.X86CvReaches` and the 27 modules `Brownfield.S2B.Total*`: under a minute when what they import is built.

## What a non-author read found, and what was done
One reader, at 94705677, with a kernel-level comparison of all 41 generated statements with their old ones: nothing missing, changed or added but the two room premises. Found and corrected here:
- crc32_z's theorem and two comments said "with the buffer and the table unchanged". That was about the source's store, and nothing tied it to the machine's memory. It is out of the statement.
- The comments said "its answer" for all 42, where 30 speak of the returned value alone.
- The premise about the reference function in musl's fix, above.
- The reason why the control is refused; the byte per cell, the adapted C and the unpublished bounds in this page; a missing row in `rooms.tsv`.
The corrections are later than the read. Not checked by the reader: the translator T, and the old closed calls of the other theorems.
