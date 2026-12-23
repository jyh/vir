# RESULTS-STEPS-CARES-PA-Z: the plain count and agent A1's count, in z (STATUS-vir rows 1029 and 1030)

Scored 2026-12-20 by the 311th vir head against PREDICTIONS-STEPS-CARES-PA-Z.md, pinned at bb8fd1f8 (09:17:17 -0800). The first
build after the pin, bf-1332, began at 09:21:00. Every build is judged by its `saltbuild EXIT` line. The generator's modes were
written after the pin, in a scratch copy, and installed in the tree with this page (the 'cares' outputs byte-equal, below).

## The results
- **Plain (row 1029).** `cares_count_x86_steps_z` (Brownfield/S2B/X86KvStepsZ.lean, bf-1332) holds on exactly the premises of row
  1021's `cares_count_x86_steps`. c-ares 1.11.0's count, compiled from its plain term, holds its value within **3,338 + 1,840 ·
  z.toNat** x86 steps, z the index of name's first zero byte. `cares_plain_steps_z_le`: that is at least 617 under row 1021's
  2,115 + 1,840 · Ln for every z < Ln, with equality at z = Ln - 1 (`_tight`). A closed instance: ClosedKvStepsZ.lean (bf-1333).
- **A1 (row 1030).** `cares_count_a1_x86j_steps_z` (X86KA1jStepsZ.lean, bf-1334's instance module, green) holds on exactly the
  premises of row 1022's `cares_count_a1_x86j_steps`, within **3,680 + 2,011 · z.toNat** steps. `cares_a1_steps_z_le`: never
  above row 1022's 1,669 + 2,011 · Ln, and EQUAL to it at z = Ln - 1. For A1 only an earlier zero makes the bound in z smaller.
  A closed instance: ClosedKA1jStepsZ.lean (bf-1335).
- Each top theorem rests on propext, Classical.choice and Quot.sound. Each says nothing of the machine's memory besides the answer.
  Row 1020-1022's limits stand.

## Scores
| id | prediction | score | evidence |
|---|---|---|---|
| PZ1 / AZ1 | labelsZ accepts each table at its first build | HOLD: `kv_labelsZ` (bf-1332), `ka1j_labelsZ` (bf-1334, the instance module built; the red was in the control module) | bf-1332, bf-1334 |
| PZ2 / AZ2 | startZ gives some (38, 0, 0) | HOLD: `kv_startZ`, `ka1j_startZ` | bf-1332, bf-1334 |
| PZ3 | plain: 3,338 + 1,840 z on exactly row 1021's premises | HOLDS. premises_same.py plain-z: EQUAL (1,310 characters each); its near miss `cares_count_x86_value` DIFFERS (1,198). | bf-1332 |
| AZ3 | A1: 3,680 + 2,011 z on exactly row 1022's premises | HOLDS. premises_same.py a1-z: EQUAL (1,439 each); its near miss DIFFERS (1,327). | bf-1334 |
| PZ4 / AZ4 | the three axioms | HOLD, for both top theorems. | bf-1332, bf-1334 |
| PZ5 | plain: CZ1 [6], CZ2 [1, 3], CZ3 [1], CZ4 [4], CZ5 [0], CZ6 [3] | HOLDS: all six proved by the kernel as named (X86KvStepsZCtl). | bf-1332 |
| AZ5 | A1: the same six lists | **FALSE at CZ3** (its falsifier, "a control at other labels than named", fired). bf-1334: EXIT=1, 1 error, the kernel refused `ka1j_cz3 … = [1]`, and only it: the one error, with the five other controls of the file checked after it. The list, measured by evaluation, is [] (bf-1336, probes/steps2/ZKA1Cz3.lean). The same evaluation gives [1] for the hardened and plain terms, whose [1] the kernel proved: a control of the method. After the model's correction (below), the regenerated control proves CZ3 = [] and the other five as named (bf-1337, EXIT=0). | bf-1334, bf-1336, bf-1337 |
| PZ6 / AZ6 | the comparisons, slack 617 and 0 | HOLD: `cares_plain_steps_z_le`/`_tight`, `cares_a1_steps_z_le`/`_tight`, on [propext, Quot.sound]. | bf-1332, bf-1334 |
| PZ7 / AZ7 | closed instances by substitution | HOLD: `cares_count_x86_steps_z_at` (bf-1333) and `cares_count_a1_x86j_steps_z_at` (bf-1335), each on the three axioms. | bf-1333, bf-1335 |
| builds | at most 6 for both rows | HOLDS: 6 (bf-1332 to bf-1337, the measurement bf-1336 included). | logs |
| 'cares' | the generator's c-ares output stays byte-equal | HOLDS: X86KjStepsZ.lean and X86KjStepsZCtl.lean regenerate byte-equal with the modes, and so does ClosedKjStepsZ.lean with mk_kj_closed_z.py's. | scratch regeneration, cmp |

## AZ5: why A1's CZ3 is [], and the model's correction
The claims model (cares_z_walk.py) asked Z ≥ c + 1 before a Z-TEST at EVERY offset c. The checker's `ldZ` asks it only for c ≥ 1
(c = 0, or c + 1 ≤ the box's Z low), so at c = 0 the model was stricter than the checker. With Z-KNOWN off, the model refused label
1 on two paths: the call to 2 (its Z-TEST at c = 0 could not raise Z) and the call to the tail (its price at the Z = 0 corner).
The corrected model (below) refuses only the second, and only where the tail is dear, and it reproduces the three lists measured on the checker. A1's tail is cheaper (labels 7 to 9: a = 1,134, 634, 266,
against 1,772, 1,258, 684 and 291), so for A1 no path of label 1 fails without Z-KNOWN.
- The correction is one condition in cares_z_walk.py, `bz[0] >= c + 1` → `(c == 0 or bz[0] >= c + 1)`, with a comment.
- Re-run on the three terms, the corrected model gives cares_z_walk.out, cares_zk_claims.out and cares_plain_zk_claims.out
  byte-equal. cares_a1_zk_claims.out differs in one line: CZ3 refuses [] (was [1]). The pinned version is kept at bb8fd1f8.
- The model's claims (rz, every a, every z low) are unchanged on all three terms: the correction moves no claim, only that control.
- For rows 1024 and 1029, CZ3's [1] stands, but in the checker it comes from label 1's call to the tail alone (RESULTS-STEPS-
  CARES-Z has the note).
What this shows, on the corrected model's account: CZ3 does not show Z-KNOWN deciding a Z-TEST at offset 0 on any of the three terms. On c-ares and the plain term
it decides one price.

## What would change these
A kernel or Lean upgrade that changes `by_kernel`'s reduction; a different claims table. Neither occurred.
