# RESULTS — STATUS-vir row 734 stages 0a + 0b: the HARDENED cares_size_fixed term and its VALUE triple (pinned e07006b)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (e07006b); the objects (the TL file from T,
the probe and the value file derived by asserted renames, then the hand edits), committed before any build; bf-473 (red), the
import fixed; bf-474 (red, stage 0a green in it), `letIteT_rule` added; bf-475 (green); ADDENDUM 1 with the red's site, the red
committed; bf-476 (the red).

**The hardened term's value is proved at L2.** `ZJ.cares_size_cvj_value`: T's `--poison-join` term for c-ares 1.12.0's size
function, run on a name whose first zero byte is at z, returns strlen + 2, with the no-fault half of the triple included. The
claim is the plain one (row 722's `cares_size_cv_value`) plus ONE premise, `hbyte`: every cell of the name's region holds a byte.
That premise is the content of hardening: an unwritten (poisoned) cell is now a fault, not a zero, so the theorem says what it
assumes about memory. The proof is the plain proof plus one step for the poison statement.

| id | measured | verdict |
|---|---|---|
| HZ1 | TL_cares_size_fixed_mcvj vs the plain TL, names normalised: ONE line differs (the dispatcher body); 0 `FAULT` constants; exactly one load at −1. | **HOLDS** |
| HZ2 | bf-474: `wf_zj`, `fn_zj`, `ok2_zj`, `wf_zj_short` GREEN, each on [propext]. But the probe's FIRST build was bf-473, which failed (5 errors) because my rename left its import on the plain TL module. | **FALSIFIED as worded ("at its first build")**; the checks hold at the second |
| HZ3 | bf-475: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `cares_size_cvj_value` takes the plain claim's hypotheses plus `hbyte`, on [propext, Classical.choice, Quot.sound]. | **HOLDS** (at the third build) |
| HZ4 | The closed example at `\.` elaborates in bf-475 (no error at it): `hbyte` by three `decide`s over j ∈ {0, 1, 2}. | **HOLDS** |
| HZ5 | bf-476 (audit, the byte facts removed from the one simp): `saltbuild EXIT=1`, **ONE error, `unsolved goals` at :93:29**, as pinned. | **HOLDS** |
| HZ6 | 4 logs (bf-473..476) against the bound 6. `git diff --name-only --diff-filter=MDR e07006b^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**5 of 6 HOLD; HZ2 false as worded** (a rename defect of mine, not the term's).

## The two unplanned reds
- **bf-473:** the renames matched `tl_cares_size_fixed_mcv`; the import line spells the module `TL_cares_size_fixed_mcv`
  (capital T, L). A rename list for a derived file must cover the MODULE names too; the census of renames printed every count
  and I did not check the import line against it.
- **bf-474:** stage 0a green; one error in z1. `vstepV` (StepperV.lean) has rules for `letE (ret a) e`, `letOp`, `ite` and the
  memory ops, but none for `letE (ite …) rest`, which is T's `--poison-join` statement. `letIteT_rule` (8 lines, from
  `letE_rule`, `ite_true_rule` and `ret_rule'`) steps it when the test is true; the byte facts decide the test.

## What it says, and what it does not
- Stage 0b of PRICE-HARDENED-CHAIN cost 4 logs against its 2–5 band (with the 0a probe). The rest of the chain (stages 1–4) is
  not done; stage 1's decision on this term was measured TRUE in row 730 (PJ5).
- `letIteT_rule` is generic and lives in this file; a later stage that steps the same statement should import it, not copy it.
- One program, one load.
