# RESULTS — STATUS-vir row 722, stage 4: cares_size_fixed's value through the x86 edge (PREDICTIONS-CARES-SIZE-X86, pinned e6304ca)

Scored by the 169th vir head on local branch `brownfield-layer`. The order:
1. the pin, with the red's tool (e6304ca, 14:03:43);
2. X86Zv (cmp-equal to its pre-pin scratch draft) and the red, committed before any build (13f42de, 14:03:47);
3. bf-420, then bf-421 (the red).

**`Brownfield.S2BX.cares_size_x86_value` is PROVED at the first build** (bf-420: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; X86Zv 1.4 s), on `[propext, Classical.choice, Quot.sound]`: every terminating source run of c-ares 1.12.0's
`cares_size_fixed` (typed instance) is matched, at some x86 step count, by an x86 state R3-related to a word run that ends `done`
with words VRel-related at `bits 64` to strlen(name) + 2, or by a resource exit, when name's first zero byte is at z inside its
region (z < 2^63). `#stmt_id` reads `IDENTICAL (the allowance fired 1 time(s))`: the statement IS G's at this instance.

## Scored
| id | measured | verdict |
|---|---|---|
| ZX1 | `zv_noFaultPV` on the three axioms, p1's up_noFaultPV proof text after the map (15 of 15 lines, measured before the pin). | **HOLDS** |
| ZX2 | `cares_size_x86_value` on the three axioms: ONE application of G and ONE rewrite by `zv_value_typed`; no S3, chain or composition lemma added. Its program hypotheses are hz0, hzL, hzero, hnz, hz63 and name's region; no range hypothesis. | **HOLDS** |
| ZX3 | STMT-ID: IDENTICAL, allowance 1. | **HOLDS** |
| ZX4 | **1 build to green** (≤ 2), 2 with the red (≤ 3), `ticket P2` each, on committed sources. `git diff --name-only --diff-filter=MDR e6304ca..HEAD -- '*.lean' tools/` lists 0 files. | **HOLDS** |
| ZX5 | bf-421 (attempts/X86ZvMutV.lean, line 80 deleted) gave `saltbuild EXIT=1` with **ONE error, at :80:13**, "Application type mismatch": the `h` of the final `exact ⟨mm, h⟩`. zv_noFaultPV has 0 errors (its axioms print clean in the red's log). | **HOLDS** |

**5 of 5 HOLD.**

## Row 722's first function, end to end
cares_size_fixed went through the whole B chain in one head, every stage pinned first and green at its FIRST build:
0a (4/4, the 168th head), 0b (6/6), 1 (8/8), 2 (6/6), 3 (6/6), 4 (5/5). Builds: bf-412 (0a), bf-413–415, bf-416, bf-417–418,
bf-419, bf-420–421: 10 logs, 6 green and 4 pinned reds, every red at its pinned site.

**Next (PRICE-CARES-ITEM5-X86's order):** cares_count (11 blocks, 7 loads, 0 stores, 4 negated tests), stages 0a–4, pinned first.
