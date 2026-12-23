# STATUS-vir row 709 step 6, S6a: p2's SIZE function's VALUE at L2 — predictions, pinned BEFORE any build

Written 2026-12-04 by the 166th vir head on local branch `brownfield-layer`, after the step's PRICE (4bfff23). The draft
`Brownfield/GreenCaresSizeV.lean` is committed beside this file, unbuilt.

## The object
T's `--movechk` term of object-CARES/cares_size_fixed.O0.ll (1.12.0's `strlen(name) + 2`, D5), `TL_cares_size_fixed_mc.lean`,
generated in row 708; not regenerated, not edited. Four blocks: 0 (`n = 0`), 1 (load `name[toIntS n]`; nonzero → 2, else → 3),
2 (`n++`, back to 1), 3, the chain's default (`return n + 2`). The state is (tag, n : `bits 64`, name's cap, 0).

## The claim
`Brownfield.CZ.cares_size_value (name z) (Ln) (fn)`: hz0, hzL, hzero (name's byte z is 0), NoZ name fn z, **z < 2^63** ⊢
`Triple (RegionAt name Ln fn) (eSize name) (PostZ name Ln fn (BitVec.ofInt 64 (z + 2)))`; PostZ = the result is that word and
name is unchanged. z < 2^63 because block 1 indexes name by `toIntS n`, the SIGNED reading of n.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| SZ1 | The claim closes on exactly those five hypotheses. Axioms `[propext, Classical.choice, Quot.sound]`. | the bf log | another hypothesis or axiom |
| SZ2 | **z < 2^63 is read at exactly ONE site:** block 1's `toIntS` step (toIntS64's range premise). NoZ is read only at the loop's zero exit. | the source | another site |
| SZ3 | **0 library lines**; the file ≤ 130 lines: the skeleton by GreenCaresSafe's template (DlZ, FatZ, the chain, the default spliced by tools/splice_default.py, FatZ_subst, sZ, PostZ, TZ, goZ, goRZ, jZ), z3, the loop z1, the entry spliced by tools/splice_entry.py, the claim, one control. | git; `wc -l` | a library line, or more |
| SZ4 | **The first build is GREEN, or every error lies in a NAMED risk site:** block 1's manual `toIntS` step; the byte read-back (`0 + c` in the load's offset); the two `BitVec.ofInt_add` closings (blocks 2 and 3). | the log | an error elsewhere |
| SZ5 | **≤ 5 builds** (≤ 3 to green + 2 reds), P2, from bf-383. Two reds pinned after the green and before their runs: R1 the range (block 1's `toIntS` step without z < 2^63); R2 the value (the claim's `z + 2` read as `z + 1`). | the logs | more builds, or a red elsewhere than pinned |
| SZ6 | **A closed control at the census witness `\.`** (bC, zC): the claim instantiates there with every hypothesis proved in place, and its result is LpC = 4 (`BitVec.ofInt 64 (zC + 2) = BitVec.ofNat 64 LpC` by `decide`), the value T's interpreter gave in step 3 (RefuteCares.roomsC). | the source, the log | a different value |

## Limits
Partial correctness; T trusted. The result is a 64-bit word: it is z + 2 as a number while z + 2 < 2^64, which z < 2^63 gives.
