# STATUS-vir row 521, step 3d: the every-a theorem from a BOUND on the bytes, not the exact count — predictions, pinned BEFORE the build

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`, after RESULTS-TARGET-B3. The exact count (1274) at a
free a did not close in any of five attempts by the elaborator's equality check. The premises do not need it:
- `hb` asks bytes < 2^64;
- `hcanon` needs base0 + bytes < 2^47 (through `asm_at_le` and `canonical_of_lt`).
This method needs only a BOUND. At ilen 15 every instruction is at most 15 bytes (branches 6 or 5, `ret` 1), so
bytes ≤ 15 × length. bf-070's `#reduce` gives the length at a free a as `fun a => 94`. 94 is a small literal, like needW's 5 and
stubHead's 35, which closed by `rfl` at a free a. **When this file is committed, the build file does not exist.** The writer is
also the builder.

## The build (one audit build of attempts/ConcreteEveryA3.lean, importing Brownfield.X86Concrete; no raised limits)
- `size_le15 (C) (hC : C.ilen = ilen15) (i) : AI.size C i ≤ 15` and `bytes_le15 (C) (hC) (l) : bytes C l ≤ 15 * l.length`, both
  general;
- `len_u (a) : (allCode (Cu a) …).length = 94 := rfl`;
- `hcanon_le (a) (hb : bytes … ≤ 1410)`, i.e. hcanon from the bound (0x400000 + 1410 < 2^47);
- `u32_add_x86_concrete`, the every-a theorem, on these.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| FS1 | `size_le15` and `bytes_le15` close as general lemmas. | the bf log | an error in either | blind |
| FS2 | `len_u` closes by `rfl` at a free a, at the default limits. | the bf log | a timeout or an error | blind, moderate confidence |
| FS3 | `u32_add_x86_concrete` closes. Its printed statement keeps exactly `ha`, hD, hrip, hs and hev (and the implicit lay, m, s, aR, σ', w). Axioms are at most propext, Classical.choice and Quot.sound. | the bf log | another hypothesis, an error, or another axiom | blind |
| FS4 | 2 builds in all: this one, then one that moves it into the library green. | `saltbuild EXIT=` | more than 2 | blind |

**What would show this file wrong:** a row edited after the build file is committed.
