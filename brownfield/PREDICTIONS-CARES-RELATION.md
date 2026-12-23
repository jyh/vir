# STATUS-vir row 709 step 6, S6d: the relation OFF THE BUG — predictions, pinned BEFORE any build

Written 2026-12-04 by the 167th vir head on local branch `brownfield-layer`, from DESIGN-CARES-RELATION.md (be2e54f), whose
definitions tools/cares_rel_check.py (5800a62) checked against cares_native on 5,471 names (0 disagreements). The file
Brownfield/GreenCaresRel.lean (**230 lines**, `wc -l`, read before this pin) is committed beside this page, unbuilt.

## The claim
`Brownfield.CR.cares_rel`: for any name, fn and z, if the name is OFF THE BUG (`¬ endsEscL (bsR name fn z 0)`: its last label
does not end on an escaped '.'), then `(enc (bsR name fn z 0)).1.length ≤ cntK name fn z`. The bytes p1's writer writes fit in
p1's own count. On the way: `rel_main` (encW against `cntL s = 1 + lc s + tl s`, by recursion on a length bound), `enc_le`
(D4's root), and `cntK_eq` (`cntK name fn z = cntL (bsR name fn z 0)`, for every z, no premise). Two changes from the design,
both definitional: `lastB` (structural) stands for `getLast?`, and MAIN recurses on a fuel bound n ≥ |s| instead of `s.length`.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| SR1 | `rel_main`, `enc_le`, `cntK_eq` and `cares_rel` close, each on `[propext, Classical.choice, Quot.sound]` or fewer; no `sorryAx`. | the bf log's four `#print axioms` lines | another axiom, a `sorry`, or an error left |
| SR2 | **The premise is needed, at a closed point:** the file's `example` closes: on `\.` (bytes 92, 46) the writer writes 3 bytes, `cntL` gives 2, and `endsEscL` holds. | the bf log (no error at the example) | the example fails |
| SR3 | **The first build is GREEN, or every error lies in a NAMED risk site:** (a) a `simp`/`simpa` normal form in lab_rest, lab_split or lab_end's cons cases; (b) rel_main's length normalisation (`simp only [List.length_…]` then `omega`) or its `tl` rewrites; (c) lastB_bsN's `exact h` across bsN's unfolding; (d) cntK_eq's closing `simp`. | the bf logs | an error outside (a)–(d) |
| SR4 | **≤ 5 builds** (≤ 4 to green + 1 red), each `PRIO=P2 ./logged-build.sh bf-NNN Brownfield.GreenCaresRel` on committed sources, numbered from bf-395. The red is pinned after the green and before its run: R1 clears `hb` (the off-the-bug premise) in rel_main's no-separator branch just before `hx`, and is predicted `EXIT=1` with ONE error, at `hx`'s line. | the logs; `attempts/CARES-REL-REDS.md` | more builds, or R1's errors elsewhere or more than one |
| SR5 | **Lines: 230** as committed; a fix during SR3's builds is reported with the final count. | `wc -l` | — (recorded) |

## Limits
Over the spec only (no T term): the version theorem that joins this to the writers' value triples is S6e. `endsEscL` is the
design's definition. Its agreement with the native census is the design check, not this file.
