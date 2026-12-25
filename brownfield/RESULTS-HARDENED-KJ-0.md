# RESULTS — STATUS-vir row 735 stages 0a + 0b: the HARDENED cares_count term and its VALUE triple (pinned d633952)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin (d633952, with PRICE-HARDENED-COUNT ADDENDUM 1);
the objects (T's print, then tools/mk_cares_count_cvj.py), committed before any build (6b6ed0e); bf-493 (green); ADDENDUM 1 with the
red's site, the red committed (89e9f3f); bf-494 (the red); an unpinned diagnostic committed with its expectation (278f67e); bf-495.

**The hardened count's value is proved at L2, with no step written for any poison statement.** `KJ.cares_count_cvj_value`: T's
`--poison-join` term for c-ares 1.11.0's count function, run on a name whose first zero byte is at z, returns the i32 word `cntK`,
with the no-fault half of the triple. The claim is the plain one (row 722's `cares_count_cv_value`) plus ONE premise, `hbyte`: every
cell of the name's region holds a byte. The proof is the plain proof with `vrunVJ` for `vrunV` and the byte fact at each read's
address placed in context before the stepper reaches it; `vrunVJ` (row 736) stepped all five statements.

| id | measured | verdict |
|---|---|---|
| HK1 | TL_cares_count_mcvj vs the plain TL, names normalised: ONE line differs (the dispatcher body); 0 `FAULT`; 5 poison statements and 5 loads at −1; byte-equal to the scratch print (`cmp` 0). tools/poison_census.py places them in blocks 1, 2, 3, 7, 8; blocks 4 and 6 load only movechk's probe. | **HOLDS** |
| HK2 | bf-493: `wf_kj`, `fn_kj`, `ok2_kj`, `wf_kj_short` GREEN at the first build, each on [propext]. | **HOLDS** |
| HK3 | bf-493: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the claim's statement differs from the plain one by exactly the `hbyte` line (`diff` of the two statements); `cares_count_cvj_value` and `k1` on [propext, Classical.choice, Quot.sound]; `letIteT` appears 0 times in the file. | **HOLDS** |
| HK4 | bf-493 is the first build and has no error anywhere. | **HOLDS** |
| HK5 | The closed example at `\.` elaborates in bf-493 (no error at it): `hbyte` by three `decide`s over j ∈ {0, 1, 2}. | **HOLDS** |
| HK6 | bf-494 (audit, `hbp1` deleted): `saltbuild EXIT=1`, **ONE error, at :158:29** (`Application type mismatch` at the second `rfl` of block 3's `ite_cases`), as ADDENDUM 1 placed it; `sorryAx` reaches `k1` and the claim through it. | **HOLDS** |
| HK7 | 2 pinned logs (bf-493, bf-494) and 1 diagnostic (bf-495) = 3 against the bound 6. `git diff --name-only --diff-filter=MDR d633952^..HEAD -- '*.lean' tools/` lists 0 (the one modified file is PRICE-HARDENED-COUNT.md, its addendum appended; prefix `cmp` 0). | **HOLDS** |

**7 of 7 HOLD.**

## Measured before the pin, and the price corrected
The price said seven poison statements; the term has FIVE. It counted `letOp .load` in the plain term (7) and assumed each load
gains a statement; the loads in blocks 4 and 6 are movechk's probes (their value is unused) and gain none. The census tool is now in
the tree (tools/poison_census.py; on the plain term it reads 7 loads, 0 statements).

## The unpinned diagnostic (bf-495): which address form the stepper meets
Each of blocks 7 and 8 got its byte fact in two forms, because the stepper's `simp` may rewrite an address before `omega` reads it.
bf-495 deleted the second forms (`fn name` at block 7, `name + (z + -1)` at block 8): `EXIT=1`, TWO errors, :101:23 (k7) and :82:23
(k8), each at its block's `ite_cases`. So the forms the stepper meets are `fn name` (simp's `add_zero` rewrote `name + 0`: the
expectation written in 278f67e) and `name + (z + -1)` (a negative offset is NOT rewritten to `z - 1`). The first forms are dead in
the green file; they stay, as pinned. **For the writers (33 blocks each): place a read's byte fact in the stepper's simp-normal form.**

## What it says, and what it does not
- Stage 0b of the count cost 2 logs plus one diagnostic, against PRICE-HARDENED-COUNT's step 2 band of 10–16 for the whole count
  chain. Stages 1–4 (typed, statics, in-range, x86, witness, main side) are not done.
- `hbyte` is the plain claim's one new premise, as for the size function; the five byte facts are instances of it, written by hand
  at five sites (the price's named risk), each one line.
