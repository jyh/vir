# RESULTS — STATUS-vir row 593: T's `--frame-cap` (PREDICTIONS-T-FRAMECAP)

Scored by the 133rd vir head on local branch `brownfield-layer`. The pin is 4e188e4 (tools/llvm2s1.py's blob at the pin:
15cb2e01ac4b, HEAD's). No Lean build was run: T is Python. Every count below comes from a tool's output in this session.

## The change
- `translate(…, framecap=False)` and `--frame-cap`. An entry-block `alloca [N x iK]` emits no `alloc`. The array's cap stays the
  state slot's projection, and the entry tuple seeds that slot (layout kind `cap`, not a pointer parameter) with
  `('cap', 'ARG_<array>')`. The `free`s before a `ret` are not emitted.
- `info['framecap']` is set only when an array is present. lean_file adds a FRAME-CAP header line, and makes a frame array a
  trailing argument when it is not a Γ₀ cap.
- Selftest arms: **A23** (shape), **A23b** (runs), and **A23c**, added after FC2's first run (below).

## Scored
| id | measured | verdict |
|---|---|---|
| FC1 | t_unchanged.py, HEAD (the pin's blob) vs the edited T, flag off: files 56, runs 3,584 (2,208 accepted, 1,376 rejected), **differ 0**, rc 0. | **HOLDS** |
| FC2 | **First run: differ 1,440 over 27 files, every one an accepted run on both sides.** Cause: in the entry tuple, T's last `else` takes TWO layout kinds, an array's cap AND a moving slot's offset (`off`). My `elif framecap:` seeded both, so every moving-slot program (adler, crc32, strlcpy, sudo, the movechk probes) changed. Fixed: `elif framecap and kind == 'cap'`. **After the fix: differ 320, exactly the 5 pinned files** (plant_R1, plant_R2, sum_copy, copy_len, read_unwritten), rc 1. 0 of the differing runs changed a rejection (every DIFFER line is ACC on both sides). | **PART FALSE** (the count, at the first run). It holds after one fix, named here |
| FC3 | A23 green: sum_copy's frame term has alloc 0 and free 0, `capvar` = {ARG_buf, ARG_src}, CAP_buf in the entry tuple, and no int constant in buf's slot at any jump. | **HOLDS** |
| FC4 | A23b green: 69 runs (n −2…20 × 3 patterns, frame pre-filled with 171) are `done`, with values EQUAL to the alloc term's. plant_R1 (n = 16) and plant_R2 (n = 17) stop at a `store index fault` in their frame terms AND their alloc terms. | **HOLDS** |
| FC5 | Mutants, in a scratch mirror (tools/ copies and symlinked object dirs). **M1** (keep the frees): 1 arm failed, A23's free count. **M2** (keep the int placeholder): 64 arms failed, A23 × 2 (caps, slot) and A23b × 62 (60 runs `stuck 'letOp store'`, 2 plants not a store index fault). 0 failures outside the A23 family in either. | **HOLDS** |
| FC6 | `llvm2s1 selftest: 0 arms failed`, rc 0, with A23, A23b and A23c. | **HOLDS** |
| FC7 | Brownfield/TL_sum_copy_fcv.lean (`--layer --no-default --cap-var --frame-cap --name tl_sum_copy_fcv`). Its header reads Γ₀ = [CAP_buf, CAP_src] (index 0 first) and carries the FRAME-CAP line. Counted by `grep -oF`: `.alloc` 0, `.free` 0, `.load` 2, `.store` 1. | **HOLDS** |
| FC8 | See the commit's `git diff --name-only --diff-filter=MDR 4e188e4..HEAD`: tools/llvm2s1.py only. Added: this file, the TL file. | **HOLDS** |

## What FC2 found, and the arm it added
- **The selftest stayed GREEN through the defect.** A23 and A23b drive sum_copy, which has no moving slot, so neither could see
  an `off` slot seeded with a cap. **The defect was caught by the comparator's pinned count, not by the arms.**
- **A23c** closes that gap. It checks that adler32_z (a moving slot, no array) translates identically with and without
  framecap. Red backwards: **M0** (the first cut's `elif framecap:` restored) fails 1 arm, A23c, and nothing else.

## Limits
- The frame term's relation to the alloc term is checked by T's interpreter on 69 + 2 runs, not proved. The two runs agree on
  values. They differ in the final store: the alloc run frees buf, and the frame run leaves the caller's 16 cells written.
- The non-cap-var frame output (a trailing `ARG_buf` argument) is compared by FC2 but never elaborated by Lean. Stage 0a builds
  the cap-var file only.
- T is still trusted (12-04 page §3 item 1). The frame step adds one more thing it is trusted for.

## Next
sum_copy stage 0a: a probe of TL_sum_copy_fcv (wfB at Γ₀'s length, fnOk, ok2), pinned before its build. It is the cap-var
template's first stage, as for strlcpy and adler (RESULTS-*-CV0).
