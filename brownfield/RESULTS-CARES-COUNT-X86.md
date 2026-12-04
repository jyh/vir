# RESULTS — STATUS-vir row 722 cares_count stage 4: cares_count's value through the x86 edge (PREDICTIONS-CARES-COUNT-X86, pinned 26bad55)

Scored by the 170th vir head on local branch `brownfield-layer`. The order:
1. the pin, with its tool (26bad55, 14:30:55);
2. X86Kv and the red, written by the tool, each cmp-equal to the pre-pin dry run, committed before any build (8540fd2, 14:30:59);
3. bf-430, then bf-431 (the red).

**`Brownfield.S2BX.cares_count_x86_value` is PROVED at the first build** (bf-430: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; X86Kv 3.3 s), on `[propext, Classical.choice, Quot.sound]`: every terminating source run of c-ares 1.11.0's `cares_count`
(the VULNERABLE count; typed instance) is matched, at some x86 step count, by an x86 state R3-related to a word run that ends
`done` with words VRel-related at `bits 32` to cntK, or by a resource exit, when name's first zero byte is at z inside its region
(NoZ before it) and cntK < 2³¹. `#stmt_id` reads `IDENTICAL (the allowance fired 1 time(s))`: the statement IS G's at this
instance.

## Scored
| id | measured | verdict |
|---|---|---|
| KX1 | `kv_noFaultPV` on the three axioms, zv_noFaultPV's proof text after the tool's map. | **HOLDS** |
| KX2 | `cares_count_x86_value` on the three axioms: ONE application of G and ONE rewrite by `kv_value_typed`; no S3, chain or composition lemma added. Its program hypotheses are hz0, hzL, hzero, hnz, hK and name's region; no range hypothesis; the source-range premise from `Placed` at Ln ≤ 2⁶⁰, as the size function's. | **HOLDS** |
| KX3 | STMT-ID: IDENTICAL, allowance 1. | **HOLDS** |
| KX4 | **1 build to green** (≤ 2), 2 with the red (≤ 3), `ticket P2` each, on committed sources. `git diff --name-only --diff-filter=MDR 26bad55..HEAD -- '*.lean' brownfield/tools/` lists 0 files. | **HOLDS** |
| KX5 | bf-431 (attempts/X86KvMutV.lean, line 81 deleted) gave `saltbuild EXIT=1` with **ONE error, at :81:13**, "Application type mismatch": the `h` of the final `exact ⟨mm, h⟩`. kv_noFaultPV has 0 errors (its axioms print clean in the red's log). | **HOLDS** |

**5 of 5 HOLD.**

## Row 722's second function, end to end
cares_count went through the whole B chain, every stage pinned first and green at its FIRST build: 0a (4/4) and 0b (6/6), 1 (8/8),
2 (6/6) by the 169th head; 3 (7/7, with one new generic rule, `srcR_mopW`) and 4 (5/5) by the 170th. Logs bf-422 to bf-431 (by
each log's EXIT line): 10 logs, 6 green and 4 pinned reds, every red at its pinned site.
- **Disclosed:** bf-431 (the red) ended before its job registry write ran, so it was never registered; it left nothing
  running.

**Next (PRICE-CARES-ITEM5-X86's order):** cares_encode_fixed (33 blocks, 23 loads, 6 stores, 6 negated tests), stages 0a–3, with a
re-price gate after its stage 3.
