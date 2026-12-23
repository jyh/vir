# RESULTS-CARES-WHOLE-X86-S3C2B-ARMB — STATUS-vir row 801, stage S3c-2b, ARM B: blocks 46 and 51 CUT; ARM A's two disclosed budgets are GONE, no statement changed

Scored 2026-12-06 by the 192nd vir head against PREDICTIONS-CARES-WHOLE-X86-S3C2B-ARMB as pinned (93169ce). Two logs of record:
bf-841 (green) and bf-842 (red), after two declared probes (bf-839, bf-840). **All five predictions HOLD.**

## Verdict
- **The whole of c-ares `ares_create_query` is in range at stage 3 with NO heartbeat budget anywhere in the chain.** SrcWj4.lean
  has 0 `set_option` lines. ARM A's `maxHeartbeats` 800,000 (w51R) and 1,000,000 (w46R) are gone.
- **No statement changed.** w51R, w46R and w46F are byte-identical to a8f8ad0's: the generator refuses otherwise. The chain over
  them (S3d's `cares_whole_srcInRange`, X1's `cares_whole_x86j_value`, X2's `cares_whole_x86j_out`) rebuilt green in bf-841, and
  its axiom lines are byte-identical to bf-837's.
- **How:** each block is 6 or 7 declarations.
  - Each piece states that T's suffix at a path through the block's guards is in range.
  - The suffix comes from tools/split_block_path.py; its free indices are exactly the state and the fix atom, or the generator refuses.
  - Each piece bridges to the next by `exact`. The red shows that bridge refuses a tail that is not T's.
- Elaboration readings (probes): the largest piece is 155,536 (c46b), under the default 200,000. SrcWj4 built in 19 s (ARM A: 36 s).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| B1 | bf-841 target `Brownfield.S2B.X86OutWj`: `saltbuild EXIT=0`; `:L:C: error` 0, `^error: …:L:C:` 0, any `error` 0; `sorry` 0; 0 lines naming a timeout or the heartbeat maximum. Built: SrcWj4 (19 s), SrcWj5, X86Wj, X86OutWj | **HOLDS** |
| B2 | `grep -cE '^\s*set_option'` on SrcWj4.lean: 0 | **HOLDS** |
| B3 | SrcWj4's 13 axiom lines at 219–231, one per declaration in file order, each `[propext, Classical.choice, Quot.sound]`. The 6 lines of SrcWj5, X86Wj and X86OutWj are `cmp`-identical to bf-837's | **HOLDS** |
| B4 | bf-842 `attempts/SrcWj4CutRed.lean`, after bf-841: `saltbuild EXIT=1`; `:L:C: error` 1, `^error: …:L:C:` 0. The one error is at **68:2** (c51b's bridge `exact`): "Type mismatch, h x✝¹ x✝ has type SrcInRange …" | **HOLDS** |
| B5 | 4 logs: bf-839, bf-840 (probes), bf-841, bf-842 (of record) | **HOLDS** |

## The pieces (elaboration only, kernel skipped; read by the generator from the probe logs, matched by name and text)
| block | piece | stretch | heartbeats |
|---|---|---|---|
| 51 | w51R | entry, the guard, 6 bindings → E,6 | 128,610 |
| 51 | c51a | E,6 → E,13 (a join) | 153,328 |
| 51 | c51b | E,13 → E,19 (a join) | 126,381 |
| 51 | c51c | E,19 → its tail guard decided | 85,882 |
| 51 | c51d | E,19,E → the jump to 52 | 117,548 |
| 46 | w46R | entry, the guard, 4 bindings → E,4 | 100,502 |
| 46 | c46a | E,4 → E,15 | 74,564 |
| 46 | c46b | E,15 → E,22 (a join) | 155,536 |
| 46 | c46c | E,22 → E,28 (a join) | 128,501 |
| 46 | c46d | E,28 → its tail guard decided | 87,039 |
| 46 | c46e | E,28,E → after its load | 47,392 |
| 46 | c46f | E,28,E,2 → cmp, split, jumps to 47 and 52 in order | 146,862 |
b51 sums to 611,749 (ARM A whole: 608,599); b46 sums to 740,396 (ARM A whole: 802,316). Most of b46's saving is the ordered
closer: in bf-839, b46's tail as one piece with ARM A's `first` closer read 262,176.

## Limits
- The readings are elaboration with the kernel skipped (the same instrument as ARM A's). bf-841 is the check that the build
  itself, under the default budget, holds every piece.
- Two pieces sit near 77 % of the budget (c46b, c51a). Between the clean cuts around each lies a store, a join and its side load,
  and no cut between them has a clean LIVE. A grown term (a seat card) would need the splitter to carry a
  bound value across a cut. It does not do that today.
- The generator's join-side-goal arm is unreachable on T's term. It is driven on a synthetic stretch only
  (logs/mk-cares-whole-s3c2b-cut-mutants.out).
