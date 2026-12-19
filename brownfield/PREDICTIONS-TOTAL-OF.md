# PREDICTIONS-TOTAL-OF: zlib's crc32_z returns (STATUS-vir row 991)

Written 2026-12-19, before any of the files below was given to Lean.

## The gap
`crc32_x86` (S2B/X86Cv.lean:40) is about every source run that returns. Nothing says that there is one, so a compiled program
that loops for ever would satisfy it. The same holds for the layer's other x86 theorems. On the source side row 862 closed
this gap once, for musl's `dn_expand` v1.1.2, with a total triple (`TripleH`) and a total twin of each rule; it rewrote the
TEXT of the proof and elaborated it again.

## The route
`totalise c` (Brownfield/TotalOf.lean) rewrites the proof TERM of c: each constant that speaks of `Triple` gets a twin with the
total triple and the total rules, and the kernel checks it. Then the generic `halts_of_link` carries the return from the term
that the proof is about to the term that the compiler was given (they have one IR program), and `crc32_x86_total` is
`crc32_x86` with that premise discharged.

## Predictions
| id | prediction |
|---|---|
| TO1 | `Brownfield.S2B.X86CvTotal` and `Brownfield.TotalOfControl` build, `saltbuild EXIT=0`, after at most one repair of the tool's own Lean. No line of the crc32 proof is edited or repeated. |
| TO2 | `#totalise_rules` prints 26 constants with a twin of the same type (`Triple` and 25 rules), and two names that are not such twins: `step_backH` and `witness_vrunVJH`. |
| TO3 | `totalise crc32_cv_value` rewrites 12 declarations: the theorem, its predicate `TCVv` and that predicate's equation, the block lemmas u0 u3 u4 u6 u8 u9, and `goCv` `goRCv` `jCv`. |
| TO4 | `crc32_cv_total`, `halts_of_link`, `cv_typed_halts` and `crc32_x86_total` depend on propext, Classical.choice and Quot.sound at most. |
| TO5 | The control: a program that calls itself for ever has a partial triple with the postcondition False, proved; `totalise` on that proof is refused by the kernel, and no constant is left behind. |
| TO6 | `crc32_x86_totalCr`, the closed call on two bytes, is proved with no source run in its proof and on the same three axioms. |
| TO7 | The rewriting is cheap: X86CvTotal alone takes less than 60 seconds. |

## What would show it wrong
- A refusal at a crc32 declaration: the proof uses that `Triple` is partial, or a rule with no twin. The message names it.
- The control accepted: then the tool, or the total triple, says nothing.

## Not claimed
No bound on the number of steps, at the source or at the machine. The exit "out of room" stays in the theorem.

## Addendum 1, 2026-12-19, after TO1 to TO5 were measured and before any file that `tools/mk_total.py` writes was given to Lean
TO2 and TO3 are FALSE as written: the map had 28 entries at its first run, because it took the names of two tactic macros for rules (it reads
theorems only now, and has 26), and crc32_z needed 11 twins, not 12.

The same step for every other program of the layer that has an x86 theorem: `tools/mk_total.py` reads 27 transfer files and writes 27 files
`S2B/Total<Xx>.lean`, with 31 halting theorems and 41 x86 theorems, each the old statement byte for byte with the premise of a returning run
replaced by `∃ σ',`.

| id | prediction |
|---|---|
| TO8 | The kernel accepts all 30 `totalise` calls. No proof of the layer uses that `Triple` is partial: on reading, the only files that unfold it are the rules' own. (One of the 31 needs no call: musl's hardened twin is total already.) |
| TO9 | All 31 halting theorems are proved by the one generic line. |
| TO10 | All 41 x86 theorems get their total form, on the same three axioms, after at most two repairs of the generator. |
| TO11 | No file takes more than 3 minutes, and all of them less than 15. |

What I doubt most is the size of the kernel's work on the three largest proofs (c-ares's whole function, sudo's whole loop nest, musl's
`dn_expand`).

## Addendum 2, 2026-12-19, before `RoomTail.lean` or any `Total<Xx>.lean` was given to Lean
**TO6 will not be measured as written.** Its build, bf-1070, was stopped by the footprint guard at 47 GB: `X86WitCr.lean` evaluates a whole run of the
source in the kernel to have one returning run. A total theorem needs no such run, so the witness gets its own file, without one.

**The other alternative of the x86 theorems, "stops out of room", can go too.** The translator's programs are loops written as tail calls, so
each call gives the room back. `Brownfield/RoomTail.lean` (generic) has a Boolean, `roomy A E F`, on the compiled code: calls in tail position
only, at most A words of argument, at most E words of ENV and F frames in any one block. If it is true, no run of any length stops out of room,
given 8·E bytes of ENV and 16·(F + 2) + 8 of STACK.

| id | prediction |
|---|---|
| TO12 | `roomy_noRes` builds after at most three repairs, on the three standard axioms. |
| TO13 | `roomy` is true of crc32_z's code for every crc and len, and the kernel can say so with the two left as variables. Its E is from 138 to 160 words: the runner of row 986 measured 1,104 bytes of ENV, 138 words, at every length from 8 to a million. Its F is 1 or 2: the runner measured 40 bytes of STACK. |
| TO14 | `roomy` is true of every program in `mk_total.py`'s list. |
| TO15 | With it, `crc32_x86_total` loses its second alternative: from a buffer, a length within it and room for E and F, the compiled program reaches the CRC-32. Nothing else is assumed beyond `crc32_x86`'s premises. |

## Addendum 3, 2026-12-19, before any statement without "out of room" was given to Lean
Measured so far: TO8 is FALSE. Four rules of the layer unfold `Triple` (`letE_val`, `letSelT_rule`, `letSelF_rule`, `letIteF_rule`), because my search
looked for one spelling; each has a total twin by hand now (`TripleHMore.lean`), and then all 30 calls are accepted. TO9 and TO10 hold: 31 halting
theorems, 41 x86 theorems. TO13's range is FALSE: crc32_z's E is 258, because a static bound takes each block at its worst; its F is 1. The numbers of all
28 programs, printed by Lean, are in `tools/rooms.tsv`: none needs more than 413 words of ENV and 2 frames.

| id | prediction |
|---|---|
| TO16 | The kernel accepts `roomy` for all 28 programs with their arguments left as variables. |
| TO17 | The 41 x86 theorems and crc32_z's get a form `…_reaches`: given room for the two numbers, the compiled program reaches its answer, with no run assumed and no alternative. |
| TO18 | `crc32_x86_reachesCr`: the premises are met at a closed call on two bytes. No source run and no word run is evaluated, and the file needs less than half of the 47 GB at which bf-1070 was stopped. |

## Addendum 4, 2026-12-19, before the second form of the witness was given to Lean
TO18 is FALSE as written: bf-1081 was stopped by the guard at 41 GB. The premises were still proved by evaluation: the start memory reads 256 cells back through 260 writes.

| id | prediction |
|---|---|
| TO19 | With the start memory read by one induction over the writes, `crc32_x86_reachesCr` builds, in less than 12 GB. |
