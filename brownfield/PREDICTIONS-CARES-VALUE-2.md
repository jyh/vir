# STATUS-vir row 709 step 4, value stage CV2: p2's writer's VALUE — the outer loop and the claim — predictions, pinned BEFORE any CV2 Lean

Written 2026-12-04 by the 165th vir head on local branch `brownfield-layer`, after CV1 (RESULTS-CARES-VALUE-1, d114b00: c8V and
c19V proved). The term is TL_cares_encode_fixed_mc (unchanged). Template: PREDICTIONS-SUDO-D6-VALUE-2 (DV2, 202 lines).

## The design (pinned here)
- **The whole-name spec `encW : List Nat → List Nat × Bool`**, well-founded on length:
  - `encW [] = ([0], true)` (the final zero);
  - `encW (46 :: r) = ([], false)` (an empty label: -1, nothing more written);
  - otherwise, with (l, R) = lab s: if 63 < |l| then ([], false) (-1 before the length byte), else
    `(|l| :: l ++ (encW (R.drop 1)).1, (encW (R.drop 1)).2)`.
  - **`enc s = encW (if s = [46] then [] else s)`** (D4: the name "." is the root).
  - `.1` is what the writer writes into q0 (all of it, also on -1); `.2` says whether it returns its length or -1.
  - **`retC x`** = `ofNat 32 |x.1|` when x.2, else `ofInt 32 (-1)`.
- **Design check, run before this pin (no Lean; the session's enc_check.py):** a transcription of lab/encW/enc against
  cares_xm_native.model in p2's room on all 5,471 census names (1,957 return -1) gives 0 disagreements. Two mutants fire: D4
  dropped gives 1 disagreement, and 63 → 64 gives 3.
- **The claim `cares_fixed_value (q0 name z) (Lq Ln) (fq fn)`**, with s = `bsR name fn z 0`:
  - hypotheses: hz0, hzL, hzero (safety's), NoZ name fn z, **z < 2^64**, hroom (safety's);
  - `Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) (eCaresFixed q0 name)
    (PostV name q0 Ln Lq fn (bv32 (retC (enc s))) (put q0 (enc s).1 fq))`.
  - **z < 2^64 is new beside NoZ:** block 16's `len > 63` reads len mod 2^64 (size_t), so a label of 2^64 bytes or more would
    pass the test, and the term would write a wrong length byte where the spec returns -1.
- **The outer loop `o4V`** at block 4, by strong induction on (z − m).toNat:
  - invariant: q0 = put q0 P fq, |P| = t, 0 ≤ t ≤ m ≤ z, and P ++ (encW (bsR m)).1 = Out with (encW (bsR m)).2 = Ok, Out and
    Ok fixed;
  - its body uses c8V once (C = |l|, Rst = R) and c19V once (W = P ++ [|l|], Wf = W ++ l);
  - block 27 either ends (R = [], the final zero) or moves to m' = p + 1 (R = 46 :: bsR (p + 1)).

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| CX1 | `cares_fixed_value` closes on exactly the six hypotheses above. Axioms `[propext, Classical.choice, Quot.sound]`. | the bf log | another hypothesis, or an axiom beyond the three | blind |
| CX2 | **0 library lines** (GreenCaresSafe AND GreenCaresV1 included: `git diff` empty). c8V and c19V are used once each, as proved. **New:** encW, enc, retC, and **at most SIX helper lemmas**, encW's equations included. | the source | a library line, or a seventh helper | blind |
| CX3 | **The case tree is safety's d4/d27/d16/d0, block for block**, in value form. The straight-line exits (32, 6, 17, 31, 30, 28) each take their premise. **z < 2^64 is read at exactly ONE place, block 16's test.** | the source | a different tree, or z < 2^64 read elsewhere | blind |
| CX4 | **One kernel control:** `enc [92, 46] = ([1, 46, 0], true)` by `decide`. Its length, 3, is step 3's NeedC, the writer's return in p2's room as measured by T's interpreter and by the kernel. | the source, the log | a different value | blind |
| CX5 | **≤ 320 lines, ≤ 8 builds** (point estimate 240 lines and 5 builds: 3 proof, 2 reds), each at P2 through ../saltbuild.sh on committed sources. | the logs; `wc -l` | more | blind |
| CX6 | **Two one-line reds, pinned to their lines after the green and before their runs:** (a) z < 2^64 unused at block 16 (it stops at the 63 test's read-back); (b) the final zero's put_snoc dropped at block 31 (it stops at block 31's continuation). | the reds' logs | a red elsewhere than pinned | blind |

**What would show this file wrong:** a row edited after CV2's Lean is committed; the spec changed after this pin.

**Not in this pin:** item 5 at L2 (step 5).
