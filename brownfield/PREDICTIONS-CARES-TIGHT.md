# STATUS-vir row 709 step 6, S6c: both writers' VALUES in a TIGHT room — predictions, pinned BEFORE any build

Written 2026-12-04 by the 166th vir head on local branch `brownfield-layer`, after S6b (RESULTS-CARES-COUNT-VALUE). The generator
tools/mk_cares_tight.py and its two outputs, Brownfield/GreenCaresVT.lean (**349 lines**) and Brownfield/GreenCaresP1VT.lean
(**355 lines**; `wc -l`, read before this pin; `--check` IDENTICAL), are committed beside this file, unbuilt.

## Why
Steps 4 and 5 proved each writer's value in a room of z + 2 (p2's sizing). The version-level item 5 (S6e) runs p1's writer in
p1's OWN room, cntK, which is smaller than z + 2 on most names. So both values are restated with the room `|(enc s).1| ≤ Lq`.

## Design check, run before this pin (tools/cares_tight_check.py, output committed)
The writer model in a room of exactly |(enc s).1| agrees with enc on all 5,471 names, and one byte less faults on all 4,105
whose output is nonempty: the room is sufficient and TIGHT.

## The claims
`Brownfield.CS.cares_fixed_value_tight` and `Brownfield.CP.cares_p1_value_tight`: each its source claim with `hroom : z + 2 ≤ Lq`
replaced by `hOutL : |(enc s).1| ≤ Lq`, the post unchanged.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| ST1 | Both claims close on their source's hypotheses with the room replaced as above, nothing else. Axioms `[propext, Classical.choice, Quot.sound]`. | the bf log | another hypothesis or axiom |
| ST2 | **The port is the generator's counted edits only:** per writer, c19V (the statement, its copy-step htL), v16 (htL made conditional on C ≤ 63), o4V (the statement; htL's removal; its four uses re-derived from |Out| ≤ Lq: v30, v16, c19's |Wf|, v28), v0V and the claim (the statement, the call); no `hroom` and no `z + 2 ≤` survive (refused). 0 library lines; 0 hand-written lines in the two outputs. | the generator; git | an edit outside these sites |
| ST3 | **The first build is GREEN, or every error lies in a NAMED risk site:** the length rewrites (`simp only [List.length_…]` then omega) at c19T's htL, o4T's v30/v16/c19/v28 derivations, and the `rw [hE, if_neg …] at h` inside them. | the log | an error elsewhere |
| ST4 | **≤ 6 builds** (≤ 4 to green + 2 reds), P2, from bf-392; the two files built in one target chain. Two reds pinned after the green and before their runs, each removing a premise by `clear` at its site: R1 c19T's hWfL at its htL; R2 o4T's hOutL at the v30 derivation. | the logs | more, or a red elsewhere |
| ST5 | **Lines: 704 generated** (349 + 355) as committed; a fix lands in the generator, and the RESULTS reports the final count. | `wc -l` | — (recorded) |

## Limits
Partial correctness; T trusted. The tight room is |(enc s).1|, so on -1 names the room counts the bytes written before -1.
