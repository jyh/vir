# PREDICTIONS-CJSON-DOMAIN: every text that is not closed makes cJSON_Minify v1.7.10 fault (row 1052)

Written 2026-12-21 by the 317th vir head, on local branch `brownfield-cjson`, before any build of the objects below. RESULTS-CJSON-S4 says of itself: "Not every text that is not closed is refuted, but two." This row is about the others.
The source's term only; x86 is not touched. The row stops at 10 builds.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

## The claim
For every text s with `minify s = none` (a string or a block comment that the text leaves open), from the buffer of |s| + 1 cells that holds s and its NUL, the run of T's hardened term reaches a state that faults. With `cj_runs` the domain is
then exact: the run is safe if and only if the text is closed, and it returns if and only if the text is closed.

## The objects
1. `Brownfield/TripleF.lean`, by `tools/mk_triplef.py` from TripleH.lean: `TripleF P e Q`, "from every store of P the run of e reaches a state that faults" (Q is there for the shape only), and a twin of each rule of the stepper. By hand: the
   six rules that the others are made of, and one new fact, `load_outF`: a load at an index outside of its region is a fault.
2. `Brownfield/FaultOf.lean`: the command `faultise c`, which is `totalise` (row 991) with these twins. The kernel checks each rewritten proof.
3. `Brownfield/GreenCjF.lean`:
   - two blocks that no closed text enters in this way, the NUL's exits from the block comment and from the string, proved with the old stepper;
   - three **doors**: blocks 3, 29 and 32 up to their first load, whatever the index is;
   - `faultise` over them and over the block lemmas of S1 to S3: no block is run again for this row;
   - the lists' part for `mini t m = none`, by `tools/mk_cjson_domain.py` from the texts of GreenCjJ2 and GreenCjJ3; the four ends of an open text by hand; one induction;
   - `cj_faults`, `cj_safe_iff`, `cj_returns_iff`.

Where the C reads behind its buffer: in an open block comment it stops at the NUL and steps over two bytes; in an open string it copies the NUL and goes on; behind a last backslash it copies the NUL as the escaped byte and goes on in the string.

## Predictions
| id | prediction |
|---|---|
| CD1 | TripleF.lean and FaultOf.lean build within 2 builds; GreenCjF.lean within 4 more; each printed name on propext, Classical.choice and Quot.sound at most. |
| CD2 | `faultise` takes every block lemma that it is given, with no rule beyond the twins of the 30 that `totalise` knows. |
| CD3 | No statement of S1 to S4 is changed, and no existing file is edited. |
| CD4 | `faultise` refuses a lemma whose proof ends in a return: `c48`. |
| CD5 (it can fail) | A red file: `cj_faults` at `/*/`, which is closed; the door of block 3 at the NUL's own index, which is in the buffer; `c48`; and `cj_safe_iff` with a region one cell longer than the text needs. |

## What would show it wrong
An open text that does not fault. Then the statement is false and the run says at which text: T's interpreter has 3,807 of them on record as stuck (RESULTS-CJSON-SPEC-0A-R), and none that is not.

*bf-1388 (red, one place, `f_block_star_nil`): Lean could not tell which text the lemma for the comment's end was meant for; it is named now. No statement has changed. TripleF.lean and FaultOf.lean are green, and `faultise` took all 20 lemmas.*

*bf-1389 (red, one place, the last line of the same lemma): a rewrite by a length with the numeral 42 in it, written without its own name; GreenCjJ2's `block_star` names it, and so does this one now. No statement has changed.*

## Addendum 1 (after bf-1390, which is green; before the red file is built)
`attempts/GreenCjFRed.lean`, bf-1391: `saltbuild EXIT=1` with exactly 4 errors. KD1 (`/*/`), line 12, "`decide` proved that the proposition … is false". KD2 (the NUL's own cell), line 16, `omega` cannot prove it. KD3 (block 48), line 19,
`faultise` refused, by the kernel. KD4 (a longer buffer), line 24, a type mismatch.
