# PREDICTIONS-CLOSED-CALLS: every `_reaches` and every `_fast` theorem at a closed call (STATUS-vir row 993)

Written 2026-12-19, before any Lean of this row was given to the compiler.

## Why
A theorem whose premises nothing meets says nothing. The old x86 theorems of the layer have closed calls: a store, a layout, a start state and a C input at which every premise is proved. The 41 theorems `…_reaches`
of row 991 have two premises more, the room, and were tried at a closed call for one program by a reader. The 41 theorems `…_fast` of row 995 speak of a new program, and were tried at none.

## The plan
36 of the 41 old theorems are applied to closed arguments in a file of the layer. A command, `closed_call NEW as NAME from TERM`, elaborates such an application, reads its arguments by the names of
the binders, and builds the application of the new theorem: an argument of the same name is taken over; the context, the program and their equations are read from the new theorem's own statement; the four facts about the
program's code (its size, its needs, its addresses, its stub) are evaluated by the kernel for the program that the new statement names; what the old call does not have is decided. The result is a theorem with no
premise, and the kernel checks it whole. The five theorems without a call take a sibling's: the same C function, or the same premises on another program.

## Predictions
| id | prediction |
|---|---|
| CC1 | 41 of 41 `_reaches` and 41 of 41 `_fast` get a closed call, and so do the two corollaries on musl's fix: 84 theorems with no premise, the three standard axioms at most. |
| CC2 | The premises decided anew are the two on the room in each, and `hOutL` in the two "tight" theorems of c-ares's name writer. Nothing else is missing. |
| CC3 | No old layout is too small for the room. The least of them has at least twice the words of ENV that its program needs. |
| CC4 | All the files build in under three minutes together, and no process of the build passes 12 GB. The code facts of c-ares's whole function are taken from the old call for `_reaches`; for `_fast` they are evaluated. |
| CC5 | The command takes at most 120 lines with its lemmas, and at most four repairs after it first goes to Lean. |

## The controls, named before they are run
| id | the change | must fail in |
|---|---|---|
| CX1 | strlcpy's call with a layout whose ENV is one word short of the 50 that it needs | the decision of `hEnv`, and nowhere else |
| CX2 | the context and the program of the OLD program given to `strlcpy_x86_fast` by hand | the kernel, or the elaborator, at `hCdef` |
| CX3 | a byte of strlcpy's source text that is not 0 at the place L of its end | the premise `hLz`, when it is decided |

## Not claimed
One call for each theorem shows that its premises can be met together. It does not show for which other inputs they can.
