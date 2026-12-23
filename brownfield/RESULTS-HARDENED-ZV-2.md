# RESULTS — STATUS-vir row 734 stage 3: the HARDENED term evaluates in range (PREDICTIONS-HARDENED-ZV-2, pinned b08162a)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (b08162a); SrcZj and SrcTypedZj derived by
asserted renames, committed before any build; bf-479 (red in z1B); the diagnostic bf-480; ADDENDUM 1 (the fix's scope and the
budget overrun, stated before the fix was built); the generic SrcRJ.lean and one step in z1B; bf-481 (red, my helper); bf-482
(green); ADDENDUM 2 with the red's site; bf-483 (the red).

**The hardened term evaluates in-range atoms at every configuration, with NO cell value assumed,** exactly the plain claim
(`cares_size_cvj_srcInRange`: name's region has length Ln ≤ 2⁶⁰, nothing else). The poison test compares the raw loaded Int,
but its results are Bools, which `Atom.InR₂` does not constrain; so no byte premise enters stage 3.

| id | measured | verdict |
|---|---|---|
| HS1 | My coin flip: `vrunRSN` does NOT absorb the statement unchanged (bf-479: 3 errors, all in z1B; `z3R`, `z2R` green). Its fallback holds: the red is in z1B only, and the fix is a step, not a premise. The step needed a new GENERIC file (SrcRJ: `srcR_letE`, `pj_head_ret` and three helpers), more than a one-line step. | **FALSIFIED** (the estimate); the fallback clause **HOLDS** |
| HS2 | bf-482: SrcTypedZj GREEN, `zj_srcInRange_typed` the plain statement renamed. | **HOLDS** |
| HS3 | bf-482: 9 printed axiom sets, all [propext, Classical.choice, Quot.sound]; 0 `sorry`. | **HOLDS** |
| HS4 | bf-483 (audit, `hLn` weakened to 2⁶³ in the claim only): `saltbuild EXIT=1`, **ONE error at :112:31**, as pinned. | **HOLDS** |
| HS5 | 5 logs (bf-479..483) against the bound 4, over by one (stated in ADDENDUM 1 before the fix's build). `git diff --name-only --diff-filter=MDR b08162a^..HEAD -- '*.lean' tools/` lists 0. | **FALSIFIED** (budget); the edit clause **HOLDS** |

**3 of 5 HOLD; HS1 (an estimate I pinned as a coin flip) and HS5 (one log over) are false.**

## What was new
`vstepRSN` (SrcRN.lean) steps a `letE` only with a `ret` head. T's `--poison-join` statement is the first `letE` with a non-`ret`
head in these proofs. `srcR_letE` (from L2's `steps₂_letE`) splits any such `letE`: the head's own run, then the continuation at
each value the head returns. `pj_head_ret` shows the poison head returns only 0 on its own store, because its else arm's load at
−1 has no value (`Store.load` requires 0 ≤ i). Both are generic: any later program's poison statement uses them unchanged.

## Where the chain stands for the hardened term
Stages 0a–3 DONE in 11 logs across row 734's three pins (bf-473..483: 4 + 2 + 5, reds included), against
PRICE-HARDENED-CHAIN's 9–16 for the whole chain. Left: stage 4 (the X86 application with `hbyte`, the
witness, the main side), on X86Zv / X86WitZv / X86MainZv's patterns.
