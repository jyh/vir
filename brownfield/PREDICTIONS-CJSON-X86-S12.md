# PREDICTIONS-CJSON-X86-S12: typing, statics and transfer for cJSON_Minify's term, in one build of five derived files (row 1053)

2026-12-24, the 371st vir head, local branch `row1053`. **Written and committed before build 5 of at most 28 (bf-1563).** No Lean has run on these five files.

## What is built
`tools/mk_cjson_s12.py` derives five modules from the hardened c-ares count's (S2B/TypedKj, StaticsKj, EnvKj, TransferKj, SrcTypedKj): the header comment replaced, ordered renames, and the edits that the tool lists. The count is the nearest program (PRICE-CJSON Addendum 5): hardened, one capability, no parameter, a `bits 32` result.

| module | what it states |
|---|---|
| S2B/TypedCj | `eTyCj`, the term annotated again; `cj_typedB : HasTypeB Γjs [true] eTyCj cjTr`; `lift_tyCj`; four controls of the checker; `cj_wfB`, `cj_fnOk` |
| S2B/StaticsCj | `cj_ok2`, `cj_hT`, `cj_good`, `cj_hlen`, `cj_link` (the typed instance and L2's `eCl` differ in annotations only) |
| S2B/EnvCj | `cj_compile_noovf`: the compiler's theorem at this term, `SrcInRange` still a premise |
| S2B/TransferCj | `cj_value_typed`: a run of the typed instance that returns from the buffer of a closed text returns the declared 0 and leaves the SPEC's buffer |
| S2B/SrcTypedCj | `cj_srcInRange_typed`: stage 3's theorem at the typed instance |

**Three places where cJSON is not the count, each an edit of the tool:** it stores (the control with crc32's checker reads `false`, as for the c-ares writer); its L2 statement is `CJV.cj_claim` over a closed text, so `cj_value_typed`'s premises and post are written new and one line of the proof names it; stage 3's theorem is `SRCCJ.cj_srcInRange`.
The context is `Γjs`, not `Γcj`: the tool's own test found `Γcj` declared in this namespace by crc32's hardened typing module, in eleven files' use.

## Predictions
| id | prediction |
|---|---|
| T1 | bf-1563, targets `Brownfield.S2B.SrcTypedCj` and `Brownfield.S2B.EnvCj`: `saltbuild EXIT=0`, 0 error lines in either order, a `Built` line for each of the five modules |
| T2 | the five files' own `#print axioms` lines are 19 (8, 5, 1, 4, 1); none names an axiom outside `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` |
| T3 | the template's proof text stands: no proof line of the five files differs from the count's but the one that names `cj_claim`. No `sorry`, no `maxHeartbeats`; `maxRecDepth` only where the count has it (14 lines: 8, 3, 0, 3, 0) |
| T4 | each of the five `Built` lines is under 60 s (the c-ares writer's, a term of 49,672 bytes: 3.0 s, 2.0 s, 0.9 s, 12 s in bf-515; this term is 67,076 bytes) |
| T5 | `ctlCj_nostore` holds as `= false`: crc32's checker refuses this term, and TypedS's accepts it with the mask `[false]` too (`ownCj_untracked`) |

**Where I would look first if T1 is false, in this order:** (1) `cjTa`: `inferA` of the state tuple, which has four Bool flags beside the two indices and the capability; if it gives nothing, `cjTa` is `tunit` and `cj_typedB` fails at its `rfl`. (2) the seven `not` of the term (`--bool-not`), which no term typed before has. (3) `cj_hT` by `decide` on the largest table that this proof text has met. (4) the application of `cj_claim`, a `def` that hides its quantifiers.

## What this stage does not say, whatever the build says
- **Nothing about memory at x86, and nothing yet about x86.** `cj_compile_noovf` ends in the word machine of S2, with a related VALUE. The buffer after the compiled run is the stage after this (the value and the buffer).
- **Runs that return only.** That a run returns is L2's `cj_total`; the total form is a later stage.
- **No witness.** No closed store is shown to meet `cj_value_typed`'s premises here.
- **The red file is not in this build.** The four controls of the checker are in TypedCj; a mutant of the transfer statement (the buffer left as it was) and of the link (another capability) are owed in the next build.

## Before the build: tools/prebuild.py refuses, and the build is fired all the same
`log`, `names` (0 findings in the 5 files) and `twice` (no name twice in 731 modules) are good. `generated` is REFUSED: 5 of its 56 modes are not rc 0, and all five are about files of LATER stages of this program. A file `Transfer<Xx>.lean` with a theorem `<xx>_value_typed` is how five generators find a program: `mk_total` would now write `TotalCj.lean` (the total form, a later stage; its dry run writes one, with a second `totalise` of `cj_claim`, which L2 has totalised already), and `mk_closed`, `mk_fast`, `mk_fn`, `mk_fn_closed` stop at a table of x86 theorems that has no row for `Cj` (`KeyError`). The other 51 modes and the 3 diffs read rc 0. So from this commit until the x86 theorems exist, `generated` reads "5 not rc 0" on this branch, and a sixth would be news.

## Wrong if
A proof line of the derived files was edited by hand after the tool wrote them; a file of the five is not what the tool writes into an empty folder; the predictions' commit is not an ancestor of the commit that holds bf-1563's log.
