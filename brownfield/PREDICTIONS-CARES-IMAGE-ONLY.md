# PREDICTIONS-CARES-IMAGE-ONLY: an image of the two passes of c-ares 1.11.0 holds nothing but its two codes (row 1144)

Pinned 2026-12-22 by the 356th vir head, before the first build of `Brownfield/S2B/TwoPassImageOnly.lean` and before the first run of the red. The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

**NOTHING HERE WAS ELABORATED BEFORE THE PIN.** The module (80 lines) and the red (19 lines) are written by hand; no line of either has been seen by Lean. A first build that is red by a slip of proof text is no falsifier. A STATEMENT that has to change is one, and so is a build count over the price.

**The question.** RESULTS-CARES-ONE-IMAGE (row 1143) says as a limit that its containments go one way: every instruction of the count, and of a writer, is one of the image (`imgU`, `imgC`) at the same address; no theorem says that an instruction of the image is one of the two. Is it so, and can Lean say it without a search of a list?

**The statements that are pinned** (the file's own text is the pin).
- `at?_app_or`: for any two lists and any address, the program whose code list is the first and then the second answers as `Option.or` of the two lists' programs' answers. `two_only`: so an instruction of it is the first list's or the second's, at the same address.
- `imgU_only`, `imgC_only`, with NO premise (not even on the table of lengths): an instruction of the image at an address is the count's at that address or the writer's.
- `imgU_one`, `imgC_one`, for a table with `ilen o ≤ 15`: it is the count's and the writer has NO instruction there, or it is the writer's and the count has none there.
- Four `example`s: `imgU_one` and `imgC_one` at s4/'s table, applied to each half of `imgU_at` and `imgC_at` (an instruction of the image at each base).

**Asked before this pin, so a record and no prediction (IO1).**
- **By the texts:** `X86.Program.at?` is the first pair of the code list at the address (`List.find?`), and `List.find?_append` is `Option.or` of the two searches. Nothing depends on what the lists are, so the two general lemmas are about ANY two lists, and no compiled program is unfolded for them. "Exactly one" is row 1138's `codes_apart` (no address has an instruction of the count and of a writer), which needs the lengths of at most 15.
- `tools/open_census.py` on the two files: 0 findings (2 named opens; `at?_app_or` and `two_only` are declared 0 times in x86lean's sources, control `Program` once). Each of the six theorem names, the module's name and the two pages' names occurred in 0 Lean and 0 markdown files of the tree.
- The module's six `#print axioms` lines are 75 to 80. No `set_option` and no `sorry` in either file. The red's site: 16:27 (the `exact` of the `none` case).

| id | prediction |
|---|---|
| IO2 | `Brownfield.S2B.TwoPassImageOnly` is green in at most two builds: `saltbuild EXIT=0`, 0 errors, no `sorry`, no heartbeat or recursion option. Its six own axiom lines on propext, Classical.choice and Quot.sound at most. The statements are those of the pin. |
| IO3 | `imgU_only` and `imgC_only` take no premise; the module's green build, its imports being built, takes under 60 seconds. |
| IO4 | The red, `attempts/TwoPassImageOnlyReds.lean`: `saltbuild EXIT=1`, ONE error, at 16:27 (R1: an instruction of a program of two lists is the FIRST list's; in the case where the first list has none, the hypothesis is about the second list and the `exact` is refused as a type mismatch). The line and the count are the prediction; the column is the less sure part (the term `hi` stands at 16:33). |
| IO5 | No file that was there is edited. |

**The less sure parts of IO2, named:** the `simp` that closes the two cases of `at?_app_or`; that `Option.or` of a written `some` and of a written `none` is what `exact` takes it for; that the image and its two programs are taken for the general lemma's three programs by unfolding (as row 1143's `writer_in_imgU` was); the four `example`s without a written type.

**Price:** the row's: 1 to 2 Lean runs, a stop at 3. Under the hold on large writes: one run at a time under the build lock, started only with 20 GiB or more free, stopped under 15.
**What would show it wrong:** a premise that `imgU_only` or `imgC_only` has to take; a statement of the pin that has to change; a build of minutes; the mutant green; an axiom beyond the three; more than two runs.
**What it will not say:**
- **Nothing of a run.** These are sentences about the answer of a program at an address.
- **Not which of the two an address belongs to,** for an address that is not written here (the two bases are, in the `example`s, and there the disjunction is not decided by the statement: each `example` only shows that the premise is met).
- **Not that a list has no pair twice.** An answer is the FIRST pair at an address; nothing here is about the list itself.
- **Not bytes, not the library's image, not one program with all three codes.**
- **The red.** R1's mutant is false (an image has an instruction at the writer's base, row 1143, and the count has none there, row 1140); the red shows only that the module's proof text, with the choice of a side taken out, does not prove it.
