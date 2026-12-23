# RESULTS-UNESC-W-X86-X12 — STATUS-vir row 828, stages X1 and X2: sudo set_cmnd's FIXED W twin at x86, its VALUE and its OUTPUT

Scored 2026-12-06 by the 202nd vir head against PREDICTIONS-UNESC-W-X86-X12 as pinned (b75a3705). Four logs of record:
bf-921 and bf-923 green, bf-922 and bf-924 red. They follow one declared probe, bf-920. **All five predictions HOLD.**

**DECLARED (the helm's condition, @130,049,419):** under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the
caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller. Both theorems below are
about that program.

## Verdict
- **`unesc_w_x86j_value`** (S2B/X86Uw.lean): take any terminating source run of sudo set_cmnd's FIXED W twin, as the typed
  instance S2B compiles. At some x86 step count it is matched either by a resource exit, or by an x86 state R3-related to a
  word run that ends `done` with words VRel-related to `(true, 0)` (user_args not NULL).
- **`unesc_w_x86j_out`** (S2B/X86OutUw.lean): the same, through `G_mem`. In the done branch, the CPU's 8-byte word at every
  cell of the four regions is what `unesc_w_cvj_value`'s post states:
  - `call` holds the unescaped arguments joined by spaces and NUL-ended
    (`put call ((joinW s1 s2 f1 f2 z1 z2 ts).dropLast ++ [0]) fu`);
  - NewArgv, s1 and s2 are unchanged.
- **The hypotheses:**
  - `unesc_w_cvj_value`'s: the caller's tags `TagsW` with `ts ≠ []`, s1's and s2's first zeros below 2^63, the heap region of
    `sizeW`'s size below 2^64;
  - the loader's facts;
  - the code-size facts `hbytes`, `hNm` and `hNt`.
- Stage 3's input is S3d's `uw_srcInRange_typed`, with its four length bounds read off `Placed`.
- These are the W twin's first x86 theorems. Each took ONE application of G (or G_mem), and both built at the first try
  (bf-920's probe and then each build of record).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| G1 | bf-921 `Brownfield.S2B.X86Uw`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; module 1.3 s. `uw_noFaultPV` and `unesc_w_x86j_value` are each on `[propext, Classical.choice, Quot.sound]`. `STMT-ID S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.unesc_w_x86j_value: IDENTICAL (the allowance fired 1 time(s))` | **HOLDS** |
| G2 | bf-922 `attempts/X86UwRed.lean`, after bf-921: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **65:23**, "Application type mismatch" (the swapped environment) | **HOLDS** |
| H1 | bf-923 `Brownfield.S2B.X86OutUw`, after bf-921: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; module 1.3 s. `unesc_w_x86j_out` is on `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| H2 | bf-924 `attempts/X86OutUwRed.lean`, after bf-923: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **88:57**, "Application type mismatch" at call's `readback_cell` | **HOLDS** |
| X3 | 5 logs for row 828: bf-920 (the probe), then bf-921 … bf-924. PRICE §3 priced X1/X2 at 4–8 | **HOLDS** |

The counts are re-derivable from the logs: `grep -cE ':[0-9]+:[0-9]+: error'`, `grep -cE '^error: .*:[0-9]+:[0-9]+:'` and
`grep -c sorry` on each, beside its `saltbuild EXIT=` line. None of the five logs carries a home-directory path.

## What this used, and what was new
- **No new Lean lemma.** The proofs are X86Wj's and X86OutWj's text with the W twin's names.
- **One new composition:** position 0 (`NewArgv`) is brought rightmost by `sep_comm hQ`. The c-ares whole never read back its
  position-0 region.
- **The generator:** `tools/mk_unesc_w_x86.py` captures everything from the W twin's own files (TransferUw, StaticsUw, TypedUw,
  SrcUwT) and refuses on any mismatch. It also checks that the post changes `call` only.

## Limits (they ride with every use of these two statements)
- **The code-size facts `hbytes`, `hNm` and `hNt` stay hypotheses.** **No closed witness exists yet**, so both statements are
  OPEN in the harness's sense (a seat card). The c-ares whole closed its two x86 statements at one
  instance in a later chain: BytesBound (row 805), the store and machine template (X86WitW4), the source run in the kernel
  (WIT4-RUN), and the main side (MAIN). The W twin's witness is the next row (829), priced before any Lean.
- Row 823's limits: two strings; the trusted allocator; `ts = []` is outside the claim (`hne`).
- Partial correctness only: a source run that does not terminate is not covered. The x86 side may end in the resource exit, which
  the statement permits, so it does not by itself promise the done branch. The c-ares whole's MAIN row discharged that at one
  instance.
- The tag deviation, as declared above.
