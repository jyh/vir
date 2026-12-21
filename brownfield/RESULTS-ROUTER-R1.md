# STATUS-vir row 528, piece R1: the router's concrete LAYOUT — results against PREDICTIONS-ROUTER-R1 (2935ac8)

*[2026-12-21: the branch `router-concrete`, which holds the Lean file and the logs of this page, is not published. The shas of it that this page cites
are not in the sha map.]*

Written 2026-12-01 by the 122nd vir head. The objects are on the main tree's LOCAL branch `router-concrete` (362b4c2, committed
by the 115th head before either build). The builds ran on box-2, the second heavy slot (helm XF @118,734,133), in a jyh/vir
clone with that branch pushed to it over ssh. The logs are at router-concrete 7b5065c, and the transport sha256 is EQUAL 3/3.

## The pin build first (not an R1 prediction; it was the hold)
- **jq-pin-k7:** the k7 pin build at jyh/vir 0fdf514. It reads `saltbuild EXIT=0` with 0 errors in both orders, after 3,144 jobs
  in 19 min. It built 155 modules: K5 27, VIRL2 25, S3 23, VIRC 20, K7 16, X86 14, VIRDeflate 11, VIRL3 9, VIRL1 9, VIRBridge 1.
- **0 mathlib modules were built or replayed.** mathlib's family was APFS-cloned from box-2's salt tree, after k7's manifest and
  salt's were matched 9/9 by script (rev, url, scope, inputRev); a planted rev read DIFFER.
- Its source hash (4ae26b2739c890bb) equals box-1's ml-pin-k7, so the same sources built clean on a second machine.

## Scores
| id | measured | verdict |
|---|---|---|
| RR1 | The 13 clauses that do not read `live` close as layU_ok's did. **7 by `simp only [layR] <;> decide`** (env_nowrap, stk_nowrap, stk_lo_le, env0_le_top, envlo_le_env0, buf_nowrap, cb_nowrap). **6 by omega** (env_stk, env_buf, env_cb, stk_buf, stk_cb, buf_cb), **5 of them over `region_toNat`**. The six take σ out of the goal through ONE shared lemma, `layR_vals` (itself `simp only [layR] <;> decide`), as layU_ok used `layU_vals`; they do not each run their own `simp only`. | **HOLDS** (the counts and the method; "each after `simp only`" is met through `layR_vals`) |
| RR2 | The 4 `_live` clauses (env_live, stk_live, buf_live, cb_live) close by `live_lt` and omega. `live_lt` is their only fact about the live side. buf_live and cb_live also take `region_toNat` for the OTHER region, as RR1's clauses do. `live_sep` is `VIRBridge.sep_of_layout (loader_ok hw hpl hc).1`, with no new proof. | **HOLDS** |
| RR3 | `hlive_r := fun _ h => h`. | **HOLDS** |
| RR4 | **k7-040** (the red, attempts/RouterR1Mut.lean, built first): `saltbuild EXIT=1`, **exactly ONE error, at :37**, `live_lt`'s final `bv_omega`: "omega could not prove the goal". Its counterexample allows p up to 1,152,921,504,606,846,889, about 2^60, which is `Placed`'s bound with no window. | **HOLDS** |
| RR5 | Every declaration is on `[propext, Classical.choice, Quot.sound]` (layR_vals, live_lt, layR_ok, hlive_r). **2 builds after the pin build** (the red, then the library GREEN at its first build, k7-041, `saltbuild EXIT=0`, 0 errors in both orders), against at most 3. Each is `ticket P1` on committed sources. | **HOLDS** |

**R1 whole: 5 of 5 predictions HOLD.** The library was green at its first build. The 115th head wrote the file under the brake,
with no build to check it against.

## What this does NOT claim
- Anything about the router's run on this layout: that is R2 onward (PRICE-ROUTER-CONCRETE: the witness's 87 symbolic cell writes,
  then the triple).
- That every k7 router result fits the window. The window p + 87 ≤ 0x2000000 includes p = 0, the placement of RouterR4,
  RouterExits and RouterDriver. Other placements are not covered.

**What would show this file wrong:** a figure that does not re-drive from the logs at router-concrete 7b5065c, or a statement that
differs from the source at 362b4c2.
