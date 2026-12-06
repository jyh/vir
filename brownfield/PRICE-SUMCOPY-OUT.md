# PRICE-SUMCOPY-OUT — STATUS-vir row 813: sum_copy's output at x86, row 804's last program (no Lean)

Written 2026-12-06 by the 193rd vir head on local branch `brownfield-layer`, after row 812. Nothing here is a prediction.

## Why it is not a generator run
The `_out` generator (tools/mk_x86_out_gen.py) reads the Transfer theorem's post for an EXPLICIT right region, `RegionAt BASE LEN (F)) σq`.
sum_copy's posts state the frame only as `∃ g', RegionAt pb 16 g'`. That holds for both the plain one (TransferSf's `sf_value_typed`)
and the hardened one (TransferSfj). They inherit it from the L2 triples, `SF.greenF` in Brownfield/GreenSumCopyFcv.lean (266 lines) and
its hardened twin in GreenSumCopyFcvJ.lean. The post there is `PostF … := v = b32 (sumTo f p m) ∧ (RegionAt p L f ∗ (fun σ' => ∃ g,
RegionAt pb 16 g σ'))`, and the loop lemma `loopF` quantifies the frame (`∀ k i s g, …`) and never says what it holds.

## The change (an internal choice; one branch)
State the frame EXPLICITLY. Let `cpy f p pb i g := fun a => if pb ≤ a ∧ a < pb + i then f (p + (a - pb)) else g a` (the first i
cells copied).
1. `loopF`: its frame is `cpy f p pb i g0` for the ENTRY frame g0, not an arbitrary g. Its post is `PostFc`, with the frame
   `RegionAt pb 16 (cpy f p pb m g0)`. The succ case's store at cell i takes `cpy … i g0` to `Function.update (cpy … i g0) (pb + i) (f (p + i))`.
   One lemma, `cpy_succ`, proved by funext and split_ifs, rewrites that update to `cpy … (i + 1) g0`.
2. `loopF_exit`, `fromTag3F` and `greenF` carry `PostFc`, in the plain and hardened files alike. Every other step is unchanged.
3. TransferSf / TransferSfj: the post's right region becomes `RegionAt pb 16 (cpy f p pb (min n 16) g)`. The value half is unchanged.
4. Then the `_out` generator, as for the other seven, on the hardened sum_copy's value file, with OutGround's tag for its ground.

## The price
- **(1)–(3), 4–8 logs.** Both green files are ports run at 8M heartbeats per loop declaration (3 `set_option maxHeartbeats`
  lines in the plain file). The store step's `Function.update` is where the time goes, and a grown term can tip a held budget
  (a seat card). Do the plain file first and port the edit to the J file by script.
- **(4), 2 logs:** the generator, its red, its ground.
- **Total 6–10 logs.** RISK: the invariant's new term inside the triple's frame could time out a loop step that passes today. Probe
  `loopF`'s succ case alone first.
- The value statements and every other headline are untouched. Only the posts gain contents.
