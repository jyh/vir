# PREDICTIONS-STEPS-CARES-PA-Z: the plain count and agent A1's count, in z (STATUS-vir rows 1029 and 1030)

Written 2026-12-20 by the 311th vir head, after row 1024's instance (8fd3b5a3) and before any line of these two instances or of
the generator's change for them. It is row 1024's route (PREDICTIONS-STEPS-CARES-Z) for row 1021's PLAIN term and row 1022's
agent A1 term, on StepsCheckZK as of 028b546c. StepsCheckZK.lean is not edited.

Every number below is read from two outputs of probes/steps2/cares_zk_claims.py (unchanged since 2d70fba1). Each was run twice
and the runs are byte-equal:
- **plain**: probes/steps2/cares_plain_zk_claims.out, on logs/bf-1284.log (CaresPlainPaths), sha256/16 c97e544eb815f75c.
- **A1**: probes/steps2/cares_a1_zk_claims.out, on logs/bf-1288.log (CaresA1Paths), sha256/16 3cb0d424c9920fc2.
The row 1020-1022 bounds in Ln are read from Brownfield/S2B/X86KvSteps.lean (2,115 + 1,840 Ln) and X86KA1jSteps.lean
(1,669 + 2,011 Ln).

## The claims
- **plain**: 11 labels, x word 5, index word 2 (none at label 0), name's base 3 and length 4, no dst (pdb = pdl = 9). rz 1,840.
  z lows: 2 at labels 2, 3, 5 and 6, 3 at label 4. a = 1,457 · 1,362 · 1,041 · 685 · 0 · 293 · 0 · 1,658 · 1,201 · 684 · 291.
  ZP on the loop [1..6] and at label 0; never on the tail [7..10].
- **A1**: 10 labels, the same words. rz 2,011. The same z lows. a = 1,628 · 1,533 · 1,155 · 742 · 0 · 293 · 0 · 1,134 · 634 · 266.
  ZP on [0..6]; never on the tail [7..9].

## Predictions
- **PZ1 / AZ1 (the checker).** NSZK.labelsZ accepts each table as written, by the kernel, at its first build.
- **PZ2 / AZ2 (the start).** `NSZK.startZ` on each main code, with 2 words (base 0, length 1, dst positions 2 and 3, past them),
  gives `some (38, 0, 0)`.
- **PZ3 (the bound, plain).** `cares_count_x86_steps_z` holds on exactly the premises of `cares_count_x86_steps`. Within
  **3,338 + 1,840 · z** x86 steps, the machine holds the value the count returns. premises_same.py gets a pair for it.
- **AZ3 (the bound, A1).** `cares_count_a1_x86j_steps_z` holds on exactly the premises of `cares_count_a1_x86j_steps`, within
  **3,680 + 2,011 · z** steps: the hardened term's numbers, since the model gives A1's label 0 the same a (1,628) and rz.
- **PZ4 / AZ4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for each top theorem.
- **PZ5 / AZ5 (controls, label by label).** CZ1, rz one less at labels [0..6]: refuses [6]. CZ2, Z-TEST off: [1, 3]. CZ3,
  Z-KNOWN off: [1]. CZ4, label 4's z low 3 -> 2: [4]. CZ5, label 0's a one less: [0]. CZ6, label 3's z low 2 -> 1: [3]. The same
  lists for both terms.
- **PZ6 (comparison, plain).** 3,338 + 1,840 z + 617 <= 2,115 + 1,840 Ln for z < Ln, with equality at z = Ln - 1.
- **AZ6 (comparison, A1).** 3,680 + 2,011 z <= 1,669 + 2,011 Ln for z < Ln, with EQUALITY at z = Ln - 1 (slack 0). For A1 the bound
  in z is never above the bound in Ln, and only an earlier zero makes it smaller.
- **PZ7 / AZ7 (closed instances).** Each top theorem is applied to closed arguments: by substitution in ClosedKvSteps.lean and
  ClosedKA1jSteps.lean.
- **Builds.** At most 6 for both rows, from the first after this pin: an instance with its controls is one build, a closed
  instance one more. One generator, mk_kj_steps_z.py with a mode per term. Its 'cares' output stays byte-equal to the committed
  X86KjStepsZ.lean and X86KjStepsZCtl.lean.

## What would show it wrong
A label refused, a control at other labels than named, a premise added, an axiom beyond the three, a start other than
(38, 0, 0), or the 'cares' output no longer byte-equal.
