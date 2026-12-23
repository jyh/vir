# STATUS-vir row 563: the S2-B census (a READ) — predictions pinned before the census

Written 2026-12-01 by the 125th vir head on local branch `brownfield-layer`, after row 562 (PRICE-CRC32-X86 7289b07).
**When this file is committed:** no file of compiler/VIRC beyond Fragment2.lean and Infer.lean has been opened for this row, and
l2/VIRL2/Typing2.lean :28-75 has been read (row 562). The census object is jyh/vir master at the forge, **0fdf514a4c3f**, read by
`git grep` and `git show` at that sha. No working tree is changed.

## The question
The brownfield brief's Addendum 7 prices S2-B (a typing that admits caps in atoms, tuples and fix types) at 10–30 builds plus 5–15 for
annotations, on the reading that S2's simulation "never reads hasCap, Mask or Split". It names what would show that wrong: an S2 lemma
that needs cap-free atoms by another route, such as an EnvRel or atom-lowering lemma that assumes a cap-typed value is only ever a
variable. Row 562 showed that crc32's terms exercise exactly that: every load's cap operand is a projection.

## Predictions
| id | prediction |
|---|---|
| SB1 | **Addendum 7's grep still reads 0 at 0fdf514.** `hasCap`, `Mask.` and `Split` have 0 hits in Sim2.lean, S2.lean and NoOvf.lean. A positive control: the same needles hit Typing2.lean. |
| SB2 | **The value relation already carries caps and pairs.** At 0fdf514, VRel (or its renamed successor) has a `cap` case (address and length) and a compositional `pair` case, as Addendum 7 read. |
| SB3 | **The load operand is the live risk, and it is real.** S2's compiler or its simulation reads a load's cap operand as `.var n`. Either the compiler pattern-matches `.letOp .load [.var n, a]`, or the simulation obtains `.var n` by inversion on ⊢₂'s `load`. So S2-B needs a NEW case for a general cap-typed atom at load (store and free alike), and at least one such site exists. |
| SB4 | **The price is HELD or RAISED, never lowered.** It is held at 24–55 (row 562) if SB3's sites are only the load, store and free cases. If an atom-lowering or EnvRel lemma also assumes a cap-free atom, each such lemma adds its own re-proof, and the census lists them. |

**What would show this file wrong:** a needle that does not reach its subject (each needle has a positive control); a census at any sha
other than 0fdf514; a row edited after the census ran.
