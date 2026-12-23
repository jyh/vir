# RESULTS-CARES-IMAGE-ONLY: an image of the two passes of c-ares 1.11.0 holds nothing but its two codes (row 1144)

Scored 2026-12-22 by the 356th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-IMAGE-ONLY (e5aa04f1: pinned before the first build of the module and before the first run of the red). Two Lean runs, bf-1539 and bf-1540.
The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180), public and repaired since 2016.

**In one sentence** (`imgU_only`, `imgC_only`, `imgU_one`, `imgC_one`, `Brownfield/S2B/TwoPassImageOnly.lean`): an instruction that an image of row 1143 has at an address is the count's at that address or the name writer's, with no premise; and for a table with every length at most 15 exactly one of the two has it, the other having NO instruction there.

It is a theorem of the Lean model about the answer of a program at an address (a list of (address, instruction) pairs, searched from its front); no machine code was run for it and nothing in it is about a run. With row 1143's containments, an image answers at every address as the count where the count has an instruction, and it has no instruction where neither code has one; FOR A TABLE WITH EVERY LENGTH AT MOST 15 it answers as its writer where the writer has one (without that premise the count's answer comes first, and nothing here says the two do not meet). No one theorem states the three parts together. *(The sentence stood without the premise until a non-author read of 2026-12-22 found it.)*

| id | prediction | outcome |
|---|---|---|
| IO2 | the module green in at most two builds; six own axiom lines on the three at most; no `sorry`, no heartbeat or recursion option; the pinned statements | **HOLDS, at the FIRST build.** bf-1539: `saltbuild EXIT=0`, `COUNTS err=0`; `Built Brownfield.S2B.TwoPassImageOnly (11s)`, the one `Built` line of the run (1048 jobs). Its six own axiom lines, 4787 to 4792 of the log: `at?_app_or`, `two_only`, `imgU_only` and `imgC_only` on `[propext, Quot.sound]`; `imgU_one` and `imgC_one` on `[propext, Classical.choice, Quot.sound]`. The word `sorry` occurs 0 times in the log. ONE warning names the module (21:80: the `simp` argument `h` of `at?_app_or` is unused; the file stays as pinned). The files are the pin's (`git diff --quiet e5aa04f1 -- Brownfield attempts tools` rc 0 at the score). |
| IO3 | `imgU_only` and `imgC_only` take no premise; the module's green build under 60 seconds | **HOLDS.** By text: each has the one hypothesis that the image has the instruction. 11 seconds for the module, its imports being built. |
| IO4 | the red: `EXIT=1`, one error, at 16:27 (a type mismatch at the `exact` of the case where the first list has none) | **HOLDS, count, site and kind.** bf-1540: `saltbuild EXIT=1`, `COUNTS err=1`. `attempts/TwoPassImageOnlyReds.lean:16:27: error: Type mismatch`: `hi` has type `none.or ({ code := l₂ }.at? a) = some i` but is expected to have type `none = some i`. The column is the `exact`'s, as pinned. |
| IO5 | no file that was there is edited | **HOLDS.** `git diff --name-status e9a60410` at the score names files with `A` only. |

**Price:** pinned 1 to 2 runs, a stop at 3; spent 2.

**What is new.**
- **The other direction of row 1143's containments.** `at?_app_or`: a program whose code list is two lists answers as `Option.or` of the two lists' answers (the first where it has an instruction, else the second). It is about ANY two lists: no compiled program is unfolded and no list is searched. `two_only`: so an instruction of such a program is the first list's or the second's.
- **`imgU_only`, `imgC_only`, with no premise**, not even on the table of lengths.
- **`imgU_one`, `imgC_one`:** with row 1138's `codes_apart` (lengths of at most 15), exactly one. Four `example`s apply them at s4/'s table to an instruction of the image at each base (row 1143's `imgU_at`, `imgC_at`): the premise is met.

## What it does not say
- **Nothing of a run,** and nothing that row 1143 does not say of one.
- **Not which of the two an address belongs to,** but for what rows 1140 and 1143 say of the two bases; each `example` shows that the premise is met and decides nothing.
- **Not that a list has no pair twice.** An answer is the FIRST pair at an address.
- **Not bytes, not the library's image, not one program with all three codes.**
- **The red.** R1's mutant (an instruction of a program of two lists is the first list's) is false for the images by rows 1140 and 1143; the red shows only that the module's proof text, with the choice of a side taken out, is refused in the case where the first list has none.
- **Read by one reader that did not write it, 2026-12-22** (the texts and the logs; this row's module is not generated, and the generator that the reader ran is row 1143's; no Lean was run): one MEDIUM, a sentence without its premise on the table of lengths, corrected on this page at d5ecaf39. *(This line read "READ BY NOBODY BUT ITS AUTHOR" until then.)* A read by a model of another provider is still owed.
