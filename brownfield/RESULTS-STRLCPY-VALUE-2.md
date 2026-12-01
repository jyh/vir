# STATUS-vir row 540, stage V2: strlcpy's VALUE — RESULTS

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, against PREDICTIONS-STRLCPY-VALUE-2 (SW1–SW6, pinned at
87f2539 before any V2 proof). The author built row 537 and V1 and wrote these predictions after seeing those proofs.

## The result
- **`Brownfield.SL.strlcpy_value` is GREEN** (bf-144, `saltbuild EXIT=0`, 0 errors in both orders) on [propext, Classical.choice,
  Quot.sound]:
  ```
  strlcpy_value (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld)
    (hLs : Ls < 2 ^ 63) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L) :
    Triple (RegionAt s Ls fs ∗ RegionAt d Ld fd) (eStrlcpy d s dsize)
      (PostV s d Ls Ld fs (BitVec.ofInt 64 L) (cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd))
  ```
- **What it says.** Let L be src's string length (the least zero, in the term's byte reading) and D the term's own dsize
  (size_t). Then every finishing run of OpenBSD strlcpy, over T's `--movechk` term:
  - **returns L**;
  - **leaves src unchanged**;
  - **leaves dst = cpy**: when D ≠ 0, the first min(D − 1, L) cells hold src's bytes (`toIntU 8 ∘ ofInt 8`), the next cell holds
    0, and every other cell keeps fd. When D = 0, dst is fd.

  No run faults: `Triple` excludes every fault. With dsize < 2^64, D is dsize.
- **Composition:** `strlcpy_v1` (V1, unchanged) with `H8V := y8V`.
  - **`y8V`:** the copied zero goes to block 15 with dst already final (`cpy_break`). The count's end stores the NUL at o = D − 1
    (`cpy_count`, o ≤ L from NoZ) or skips it at D = 0 (`cpy_empty`), then scans.
  - **`y12V`:** the scan stops exactly at L. The zero arm gets o = L from its byte, NoZ o and NoZ L.
  - **`y15V`:** returns `ofInt 64 (L + 1 − 0) − 1` = `ofInt 64 L` (`ret_val`).

## Scores
| id | measured | verdict |
|---|---|---|
| SW1 | `git diff --quiet 104c32b HEAD -- GreenStrlcpyV1 GreenStrlcpy1 GreenStrlcpy2 Stepper StepperV Green TL_strlcpy_mc`: rc 0. | **HOLDS** |
| SW2 | `strlcpy_value` takes exactly hds, hLs and L's four facts. The post is as pinned (the statement above, from the source at de69f87, the bf-144 build), on the three axioms. D is the term's reading, so the claim needs no `dsize < 2^64`. | **HOLDS** |
| SW3 | The extra lemmas: the three spec equations (`cpy_count`, `cpy_break`, `cpy_empty`), ONE return lemma (`ret_val`: `ofInt_add`, then `add_sub_cancel`) and ONE Bool fact (`not_dec_false`). `subNsw64` is reused. No rule is added (SW1's diff). | **HOLDS** |
| SW4 | `y12V`'s invariant is `0 ≤ o`, `NoZ s fs o` and `g = h`, nothing more about dst. The zero arm derives o = L by omega cases after refuting each side with a zero byte. | **HOLDS** |
| SW5 | Each mutant is one line (`diff`), committed with the author's expectation before its run (dff490c). **Ra** (`cpy` with `min D L`): **bf-145 RED, TWO errors**, `cpy_count` :19 and `cpy_break` :26, each a `rw` that finds no `min (D − 1) L`. Under the mutant, `cpy_count`'s STATEMENT is false (the NUL lands one cell late when L ≥ D). `cpy_break`'s statement is still TRUE (L + 1 < D gives min D L = L); its proof fails only because it names the spec's syntax. **Rb** (the return claimed as `ofInt 64 (L + 1)`): **bf-146 RED, ONE error**, y15V :55, the `show` fails because the term returns L. **Rc** (`clear hLn` in the zero arm): **bf-147 RED, ONE error**, :85, `hLn` unknown in the step deriving o = L. 0 errors elsewhere in all three. | **FALSE as written** (Ra gives two errors, not one; Rb and Rc HOLD) |
| SW6 | **133 lines ≤ 200; 5 builds ≤ 6** (bf-143 … bf-147), each `ticket P2`, each on committed sources. bf-143 was a slip of my own: ONE error, `y15V`'s `show` named `Atom.const` without `Atom₂`, so its signature was unresolved. Home paths: bf-143's LEAN_PATH trace was redacted before `git add`; bf-144 … bf-147 had 0. **Row 540 is within its price: 276 lines ≤ 450, 7 builds ≤ 12.** | **HOLDS** |

## Row 540, whole
- **Two files, 276 lines** (V1 143, V2 133) and **7 builds**. The price was 300–450 lines and 6–12 builds, so it came in under the
  line band.
- **The price note's "what would show this wrong":**
  - no stepper rule was added;
  - no hypothesis beyond hds, hLs and the least zero L;
  - 276 ≤ 450 lines;
  - 7 ≤ 12 builds.
- **Predictions:** 11 pinned (SV1–SV5, SW1–SW6), 9 HOLD. SV4 and SW5 are FALSE as written, both on an error COUNT. Both
  undercounted the same way: **a mutant of a SPEC definition reds every proof step that names the spec's syntax, not only the
  steps whose statement it falsifies.** Each time I committed the corrected count before the run, and it held.
- **The price note's three reds, each where its arithmetic says:** the NUL one cell late (`cpy_count`), the return L + 1 (block 15's
  ret), and a non-least zero (the scan's stop).

## What this does NOT claim
- That T is correct: the proof is about TL_strlcpy_mc as printed.
- Anything about cells of dst beyond Ld or of src beyond Ls: the regions are the frame.
- That C's `strlcpy` returns `size_t` L for ALL inputs. The claim needs L < Ls < 2^63, and returns `ofInt 64 L`.

**What would show this file wrong:** a figure that does not re-drive from the logs and shas named, a mutant that is not the
one-line change `diff` shows, or a statement that differs from the source at de69f87, the bf-144 build.
