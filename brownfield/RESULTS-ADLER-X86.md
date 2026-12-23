# RESULTS — STATUS-vir row 588 stage 4: adler32_z through the x86 edge, by G (PREDICTIONS-ADLER-X86)

Scored by the 132nd vir head on local branch `brownfield-layer`. The pin is fdb3fcd. X86Av.lean and the red were committed at
f4a2cc4, before any build.

**`Brownfield.S2BX.adler_x86` is PROVED** (bf-297: `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, no `sorry`;
X86Av 1.1 s). On [propext, Classical.choice, Quot.sound]:
- every terminating ⟶₂ run of adler32_z's typed instance is matched, at some x86 step count, by an x86 state R3-related to a word
  run that ends `done` with `VRel … (bits 64) (valOf (bits 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len))) ws`: zlib's
  Adler-32 of the len cells at buf, continued from adler;
- or it takes S3's resource exit.
It is the fourth program through the x86 edge, and **the first whose x86 statement is written FROM G**, with no per-program
composition.

| id | verdict | receipt |
|---|---|---|
| AX1 | **HOLDS** | `av_noFaultP` on the three axioms, with uv_noFaultP's proof text after names. The two casts are `⟨Int.natCast_nonneg _, by exact_mod_cast hlen⟩` and `by exact_mod_cast hL`. |
| AX2 | **HOLDS** | `adler_x86`'s proof is `intro`, ONE application of `S3.B.G.compile_x86_noovf`, ONE `rw` by `av_value_typed`'s first conjunct, and `exact`. Every premise of G comes from stages 1–3 (av_typedB, av_wfB, av_fnOk, av_ok2, av_hlen, av_good, av_hT, envRel_cap1, av_srcInRange_typed), from `loader_ok`, and from av_noFaultP. Lb ≤ 2⁶⁰ is read from `Placed`. No new S3, chain or composition lemma. |
| AX3 | **HOLDS** | The program hypotheses are adler_cv_value's (`len < 2⁶⁴`, `len ≤ L`, and hb0 on the len = 1 path), the two S2 ranges (`inRange adler`, `inRange len`), and buf's region (hP, and its lookup). There is no cell value and no Args. The rest are G's x86-side premises, as unesc_x86_of_gen's. |
| AX4 | **HOLDS** | 81 lines (≤ 110). **1 build to green** (bf-297), 2 with the red (≤ 3), `ticket P2`, on committed sources. `git diff --name-only --diff-filter=MDR fdb3fcd..HEAD` lists 0 files. |
| AX5 | **HOLDS** | X86AvMutV (line 75 deleted, by tools/mk_adler_x86_red.py) gave bf-298 `saltbuild EXIT=1` with **ONE error, at :75:13**: the `h` of the final `exact ⟨mm, h⟩`. Its type relates `valOf w`, not adler's value. av_noFaultP has 0 errors. The mutant's `#print axioms adler_x86` shows `sorryAx` (error recovery), which is the red's own receipt. |

## What happened
- Row 588 went from stage 0b to the x86 edge in this head: 0b, 1, 2, 3 and 4 were each green at their first build, and every
  pinned red landed at its site and count (stage 0b's MA and MB, stage 2's MutL, stage 4's MutV).
- The cost was in stage 3, and it was paid before the pin, by three measurement audits (bf-293 … 295, RESULTS-ADLER-SRC).
- G (row 583 step 1) made stage 4 one application: the composition crc32, strlcpy and D6 each wrote is now a theorem.

## Next
Row 588 is DONE. Row 583 step 2 (the MetaM `#stmt_id` against G) is next in the O111 queue. A mojave O95 read ask comes first.
