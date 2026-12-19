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
