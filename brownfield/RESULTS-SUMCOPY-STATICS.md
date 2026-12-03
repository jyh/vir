# RESULTS — STATUS-vir row 595, stage 2: sum_copy's statics, its value on the typed instance, and env (PREDICTIONS-SUMCOPY-STATICS, 2a57366)

Scored by the 134th vir head on local branch `brownfield-layer`. The order:
1. the pin (2a57366), written with the 133rd head's drafts read, as its own text states;
2. StaticsSf, EnvSf, TransferSf (unedited since the pin, by sha256 at the pin) and SF6's red, by tools/mk_sumcopy_statics_red.py
   (5ceb057);
3. bf-312 green and bf-313 the red. Both waited about 75 minutes on the fleet lock.

**GREEN at the FIRST build** (bf-312: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; StaticsSf 4.2 s, EnvSf 1.2 s,
TransferSf 2.5 s).
- `Brownfield.S2BE.sf_compile_noovf`: every returning ⟶₂ run of sum_copy's typed S2B instance over its frame is matched by a
  compiled word run that ends `done` with a VRel-related result. The run starts from `[scaleLay pb, 16, scaleLay p, L]`. Its one
  open premise is `hsrc`, which is stage 3.
- `Brownfield.S2BS.sf_value_typed`: such a run returns `b32 (sumTo f p (min n 16))` read through `valOf`, with src unchanged and
  the frame holding some bytes.
- Both are on `[propext, Classical.choice, Quot.sound]`. Every static premise and `ctlF_ok2_big` is on `[propext]`.

## Scored
| id | measured | verdict |
|---|---|---|
| SF1 | `sf_ok2` is green with `show ((inRange n && true) && Tm.ok2 sfBody) = true`, one bind's shape: the `.w32` bind changed nothing. `ctlF_ok2_big` (n = 2^63) is `false` by `rfl`. | **HOLDS** |
| SF2 | `sf_hT`, `sf_good`, `sf_hlen` and **`sf_link` by `rfl` with [cap pb, cap p]**, all on [propext]. | **HOLDS** |
| SF3 | `sf_value_typed` is green on the three axioms. It is TransferSv's text with sum_copy's names (`s1_refines`, the link, `s1_converse`, `SF.greenF`). **No new ⟶₂ lemma**, and no hypothesis names g's contents. | **HOLDS** |
| SF4 | `sf_compile_noovf` is green on the three axioms. It uses `envRel_cap2 hb hs` UNCHANGED, `loader_ok`, and `VIRC.B.compile_refines_noovf` with stage 1's `sf_typedB`, `sf_wfB` and `sf_fnOk`. **The frame enters exactly as src does:** one lookup, `σ.R.lookup pb = some 16`. | **HOLDS** |
| SF5 | **63 + 52 + 32 lines** (≤ 70, 60, 40); **2 builds** (bf-312 green, bf-313 the red; ≤ 3), each `ticket P2` on committed sources. `maxRecDepth 200000` was carried on each `rfl` over the term and not measured. | **HOLDS** |
| SF6 | attempts/StaticsSfMutL.lean (one line, :54: the cap list `[cap p, cap pb]`), bf-313 `saltbuild EXIT=1`. **TWO errors, both on `sf_link`:** :52:0 (`Not a definitional equality`, at the declaration's head) and :54:95 (`Type mismatch`, the term). 0 errors elsewhere, and 0 in the other order. **The site, exactly:** the first error is at line 52, the declaration's docstring. The `set_option … in` the pin named is line 51. RESULTS-STRLCPY-STATICS SS5 records its first error at that set_option line; StaticsSf has a docstring between the two. The count and the declaration are as pinned. | **HOLDS** |

## Reading
- **The frame costs stage 2 nothing new.** A second region enters compile_refines_noovf as strlcpy's dst did: one `VRel.cap` by
  the generic `envRel_cap2`, with the frame first in Γ₀'s order.
- **SF6 repeats the count rule** of RESULTS-STRLCPY-STATICS SS5: a failed `:= rfl` theorem reports two errors.

## Limits
- Partial correctness only, as strlcpy's TransferSv: a run that returns, returns the value.
- `hsrc` (SrcInRange) is stage 3 (PREDICTIONS-SUMCOPY-SRC, 71df77d).
