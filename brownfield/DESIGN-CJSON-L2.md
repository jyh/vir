# DESIGN-CJSON-L2: how the claim of GreenCjJ.lean is to be proved (row 1048, S2 and after)

Written 2026-12-21 by the 315th vir head. A proposal, not a result: nothing here is built. *[Rows 1048 and 1049, the same day: built as it stands, but for one lemma for each block in the outer loop; RESULTS-CJSON-S2.md to S4.md.]*

`mini` reads one byte for each step, and T's term passes one loop header for each step but two. So the loops need no induction of their own. For each mode m and each way the text can begin there is ONE step lemma in CPS: from
the header of m at (pre, c :: t, K), and the statement at the next header, conclude. One induction on the length of the text, over all modes at once, closes `Hdr` for every header, and `claim_of_top` does the rest.

`At n m t` below stands for `Hdr` at header n in mode m with t still to be read (pre and K universally quantified; b1 to b4 free).

| lemma | the text begins with | blocks | needs | gives |
|---|---|---|---|---|
| `top_nil` (S1) | the NUL | 3, 47, 48 | nothing | At 3 top [] |
| `line_nil` | the NUL | 15, 17, 19, 42 to 46 | At 3 top [] | At 15 line [] |
| `line_nl` | 10 | 15, 16, 17, 19, 42 to 46 | At 3 top (10 :: t) | At 15 line (10 :: t) |
| `line_step` | another byte | 15, 16, 17, 18 | At 15 line t | At 15 line (c :: t) |
| `block_end` | `*/` | 23 to 27, 29, 41 to 46 | At 3 top t | At 23 block (42 :: 47 :: t) |
| `block_step` | another byte, or `*` with no `/` behind it | 23, 24, (25), 26, 27, 28 | At 23 block t | At 23 block (c :: t) |
| `str_end` | 34 | 32, 33, 34, 38, 40 to 46 | At 3 top t, with K ++ [34] | At 32 str (34 :: t) |
| `str_esc` | 92, then any byte | 32 to 37 | At 32 str t, with K ++ [92, c] | At 32 str (92 :: c :: t) |
| `str_step` | another byte | 32 to 35, 37 | At 32 str t, with K ++ [c] | At 32 str (c :: t) |
| `top_white` | 32, 9, 13, 10 (four lemmas or one) | 32: 3, 4, 5, 46. 9: 3, 4, 6, 7, 45, 46. 13: 3, 4, 6, 8, 9, 44 to 46. 10: 3, 4, 6, 8, 10, 11, 43 to 46 | At 3 top t | At 3 top (c :: t) |
| `top_line`, `top_block` | `//`, `/*` | 3, 4, 6, 8, 10, 12, 13, then 14, or 20, 21, 22 | At 15 line, At 23 block, the same text | At 3 top |
| `top_quote` | 34 | 3, 4, 6, 8, 10, 12, 20, 30, 31 | At 32 str t, with K ++ [34] | At 3 top (34 :: t) |
| `top_plain` | another byte | 3, 4, 6, 8, 10, 12, 20, 30, 39 to 46; a `/` with neither behind it by 13 and 21 too | At 3 top t, with K ++ [c] | At 3 top (c :: t) |

- **S2 is the nine lemmas of the three inner loops** (`line_*`, `block_*`, `str_*`); S3 is the top's; S4 is the induction.
- The block numbers are read by a script from the term's own jumps (`TL_cjson_minify_mcvj.lean`, each block's targets and the constant it compares with).
- **The order of the induction:** `top_line` and `top_block` go to an inner header at the SAME text, and `line_nl`, `line_nil` come back to the top at the same text. That is not a circle: `//` and `/*` do not begin with 10 or a NUL. For the
  induction it is easiest to take the first `line_step` (and the first `block_step`) into `top_line` (`top_block`), so that every lemma goes to a strictly shorter text but for `line_nl` and `line_nil`, which come
  from line to top; order the pairs (length, mode) with top below line.
- **`none`:** `Hdr` assumes `mini t m = some r`, so where the text ends in block, close, str or esc there is nothing to prove; `simp [mini] at h` ends it.
- **The in-place part** is only in `str_*`, `top_quote`, `top_plain` and `top_nil`: each is one read by `cur_read` and one store by `cur_store`, then `SR.regionAt_congr`. The store that the stepper leaves is
  `(BitVec.ofInt 8 (g (p + j))).toNat`; `toNat8` turns it into the byte.
- **The tests** at 16 (`== 10`), 24, 25 (`== 42`, `== 47`), 33 (`== 34`) and 35 (`== 92`) are read back as `rd_bs` and `rd_dot` are: one instance of `SU.rd8` for each constant.
- **Phis:** 24, 36, 37 and 49 are T's Booleans for the four `&&`s; `Hdr` leaves them free, so a jump may bring any value.
