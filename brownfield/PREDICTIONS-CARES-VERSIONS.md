# STATUS-vir row 709 step 6, S6e: the VERSION THEOREM — predictions, pinned BEFORE any build

Written 2026-12-04 by the 167th vir head on local branch `brownfield-layer`, after S6d (RESULTS-CARES-RELATION). The file
Brownfield/GreenCaresVersions.lean (**60 lines**, `wc -l`, read before this pin) is committed beside this page, unbuilt.

## The claim
`Brownfield.CV.cares_versions`: for a name OFF THE BUG, in both versions' domains (the shared NoZ, zero and length premises;
p1's cntK < 2^31 and labsLt (2^31); p2's z < 2^63), four triples hold together:
- p1 (1.11.0): its count returns cntK, and its writer, run in a room of EXACTLY cntK, ends in the post;
- p2 (1.12.0): its size returns z + 2, and its writer, run in a room of z + 2, ends in the SAME post (the bytes `enc` writes and
  its return).
p1's room is S6d's bound (`cares_rel`) through `cares_p1_value_tight`. p2's needs no tight room: it uses step 4's
`cares_fixed_value` directly. This is the design's stated alternative, so S6d is not needed on p2's side. The L2 composition
(allocate what the size or count returned, then write) is by statement, as the design says.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| SV1 | `cares_versions` closes from the five composed theorems and three side conditions (p1's room from `cares_rel` by omega; z < 2^64 from z < 2^63; z + 2 ≤ (z + 2).toNat), on `[propext, Classical.choice, Quot.sound]` or fewer; no `sorryAx`. | the bf log's `#print axioms` line | another axiom, a `sorry`, an error left |
| SV2 | **It is not vacuous: a closed instance off the bug elaborates** at the name "a" (bytes 97, 0), z = 1, output region at 64. Every premise is discharged by `decide` or `simp`. Beside it, at "a", p1 counts 3 and the writer writes 3 bytes, so the room is tight. | the bf log (no error at either example) | an example fails |
| SV3 | **The first build is GREEN, or every error lies in a NAMED risk site:** (a) a name the opens resolve to the wrong namespace's constant (a seat card); (b) the `decide` for 2^63 < 2^64; (c) the witness's `simp` for `labsLt` or `endsEscL`, or its `decide` over `bsR`/`cntK`; (d) an argument-order slip in the `refine`. | the bf logs | an error outside (a)–(d) |
| SV4 | **≤ 4 builds** (≤ 3 to green + 1 red), each `PRIO=P2 ./logged-build.sh bf-NNN Brownfield.GreenCaresVersions` on committed sources, numbered from bf-398. The red is pinned after the green and before its run: R1 clears `hoff` (the off-the-bug premise) just before `cares_rel`'s use at :38, predicted `EXIT=1` with ONE error, at :38. | the logs; `attempts/CARES-VERSIONS-REDS.md` | more builds, or R1's errors elsewhere or more than one |
| SV5 | **Lines: 60** as committed; a fix is reported with the final count. | `wc -l` | — (recorded) |

## Limits
Partial correctness; T trusted; the writers' triples are about T's terms of the two versions' code. On the bug the clause is
needed: step 3 (RefuteCares) refutes p1's writer in p1's room at `\.`, and S6d's closed control shows 3 bytes against a count
of 2.
