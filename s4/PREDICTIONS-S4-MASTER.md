# PREDICTIONS — do the bytes change under master's compiler?

Pinned 2026-12-19, before master's compiler has emitted any of the three programs.

**Why.** Both S4 pages have this limit: the theorems are about the compiler at 859bce8b, which `k7/` pins, and the compiler on master has
changed since. Between the two, `compiler/VIRC`, `s3/S3` and `l2/VIRL2` gained the fixed-width integer layer and much proof text. This
row asks whether master's compiler still emits the same three programs. It proves nothing: the theorems stay about 859bce8b.

## What was read before this was pinned
The diff 859bce8b..2e1bf2ec of the code generator. `s3/S3/Lower3.lean` has no removed line: `gen` gains one case, for a new operation, and
`compiler/VIRC/Lower2.lean` gains two, for a new constant and the same operation. F and the DEFLATE step use neither. `l3/VIRL3/Router.lean`
and `deflate/VIRDeflate/Step.lean`, the two sources, are the same files at both.

## The run
`s4-master.sh` makes a small Lake project that has master's `s3/` as a dependency by path, and the source files of `l3/` and `deflate/` as
libraries, so that the programs' own text is elaborated over master's `l2/`. `EmitMaster.lean` is `Emit.lean` with its two import lines
replaced. Nothing of `k7/` is used. The instruction lengths are the committed tables.

## Predictions
- **CM1.** The three listings (address, length, text and Lean's `repr` of every instruction, and the last line with the sizes and the exit
  addresses) are byte-equal to the ones that the pinned compiler gave. Their sha256, recorded now from the runs scored on the two pages:
  - router: 54bcf294d5949955ac5a16345bf538a1f32fa905b609b2792468bd7e4d464917, 731 instructions
  - router without index checks: 16270d7a88187adb229b8064437ca5da109f6a16baea7cedfe25158ce8ed8590, 651
  - DEFLATE and its driver loop: 03744f5d62112391b8035acd27ead56aa0e3f748907873c11f9de121ec06fee3, 14,173 and 11
- **CM2.** So the four images made from them are byte-equal to the committed `image/*.bin`, and what the x86-64 jobs ran is also what
  master's compiler emits.
- **CM3.** No file of the repository is edited to get there, and no proof is elaborated except those in the imported libraries.

## Control
- **MR1.** In a copy of `Router.lean`, the 24 of F's length test is 25. The router's listing differs from the pinned one in exactly one
  line, whose constant is 25 and was 24.

If CM1 is false, the page says which instructions changed and why, and the two pages' limit stays, with that fact in it.

## Addendum 1 (2026-12-19): MR1 is false as pinned, and what replaces it, pinned before it runs
MR1 was run (s4m-003-mr1) and 695 of the 732 lines differ, not one. Exactly one instruction changed, `mov rax, 24` to `mov rax, 25`. But the
new text is not in the table of lengths, so the emitter gave it length 1 where `mov rax, 24` has 7, and every later address moved by 6.

- **MR2.** The same change of F, with a table that has one more line: `mov rax, 25`, with the length of `mov rax, 24`. The router's listing
  differs from the pinned compiler's in exactly one line, that instruction.
