# STATUS-vir row 709 step 6, S6b: p1's COUNT's VALUE at L2 — predictions, pinned BEFORE any build

Written 2026-12-04 by the 166th vir head on local branch `brownfield-layer`, after S6a (RESULTS-CARES-SIZE-VALUE). The draft
`Brownfield/GreenCaresCountV.lean` is committed beside this file, unbuilt, at **269 lines (`wc -l`, read before this pin)**.

## The object
T's `--movechk` term of object-CARES/cares_count.O0.ll (1.11.0's count, verbatim but D-cuts; `int len`), `TL_cares_count_mc.lean`,
generated in row 708; not regenerated, not edited. Ten tested blocks and a default: 0 (`len = 1, p = 0`); the loop 1–6 (1 reads
name[p]; 2 tests '\\'; 3 reads name[p + 1]; 4 moves p past an escape, with movechk's probe; 5 `len++`, `chk addNsw .w32`; 6
`p++`, with the probe); the tail 7–9 (7 reads name[0]; 8 reads name[p − 1] against '.'; 9 `len++`); 10, `return len`.

## The claim and the design check (run before this pin: tools/cares_count_check.py, output committed)
`Brownfield.CK.cares_count_value (name z) (Ln) (fn)`: hz0, hzL, hzero, NoZ name fn z, **cntK name fn z < 2^31** ⊢
`Triple (RegionAt name Ln fn) (eCount name) (PostK name Ln fn (BitVec.ofNat 32 (cntK name fn z)))`, where
`cntK = 1 + lc s + (if 0 < z ∧ byt name fn (z − 1) ≠ 46 then 1 else 0)`, s = name's bytes before z, `lc` counting an escape pair
once. The check: cntK transcribed agrees with cares_native.count_p1 on all 5,471 names (mutants C1 4,008 and C2 4,101 fire); at
scaled bounds B ∈ 2..11 the model's `int len` overflows iff cntK ≥ B (0 disagreements; mutant D1, the final +1 ignored, 4,097).
B = 1 is degenerate (len starts at 1) and was excluded after a first run that read 5,471 false disagreements from it.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| SK1 | The claim closes on exactly those five hypotheses. Axioms `[propext, Classical.choice, Quot.sound]`. | the bf log | another hypothesis or axiom |
| SK2 | **The bound is read at exactly the two `len++` sites:** block 5 (k1's fit, from C < 2^31) and block 9 (k9's fit, from cntK < 2^31). With the design check it is EXACT, so **ERRATUM E1's count sentence ("on a name of 2^31 − 1 bytes or more the count itself overflows") is FALSE as written**: the count overflows from cntK = 2^31, i.e. from 2^31 − 2 counted bytes when the final `len++` runs and from 2^31 − 1 when it does not, with an escape pair counted once. Written as E1b after the green, with the census of copies. | the source; the reds | a third site, or the bound does not close |
| SK3 | **0 library lines**; the file stays ≤ 300 lines (269 at this pin); new: lc, cntK and at most two helpers (lc_cons_ne, lc_esc). | git; `wc -l` | a library line, more lines, a third helper |
| SK4 | **The first build is GREEN, or every error lies in a NAMED risk site:** the movechk probe blocks 4 and 6 inside H5; the byte read-backs (blocks 1, 3, 7: i8 and sext forms); block 8's offset `z + -1` against byt's `z − 1`; the claim's three `simp` closings of cntK's `if`. | the log | an error elsewhere |
| SK5 | **≤ 7 builds** (≤ 5 to green + 2 reds), P2, from bf-389. Two reds pinned after the green and before their runs, each removing a premise BY `clear` at its site (S6a's lesson): R1 the bound at block 5's fit; R2 the spec (cntK's tail test read as `= 46`). | the logs | more, or a red elsewhere than pinned |
| SK6 | **The closed control at the census witness `\.` (a BUG name):** `cntK 0 (byteF bC) zC = LqC` by `decide` (2, T's interpreter's value in step 3: one short of the 3 bytes the writer writes), and the claim instantiates there with every hypothesis proved in place. | the source, the log | a different value |

## Limits
Partial correctness; T trusted. The result is an i32 word; under the domain it is cntK as a number.
