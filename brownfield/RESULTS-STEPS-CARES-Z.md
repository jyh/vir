# RESULTS-STEPS-CARES-Z: c-ares's hardened count, its step bound in z (STATUS-vir row 1024, route step 3)

Scored 2026-12-20 by the 311th vir head against PREDICTIONS-STEPS-CARES-Z.md, pinned at 2d70fba1 (08:53:30 -0800), and its
addendum 1 at ec30185e (09:01:53), written before any build after the pin. The first build after the pin, bf-1325, began at
09:01:59 (its `logged-build: start=`). Every build below is judged by its `saltbuild EXIT` line.

## The result
`cares_count_x86j_steps_z` (Brownfield/S2B/X86KjStepsZ.lean, bf-1328) holds on exactly the premises of row 1020's
`cares_count_x86j_steps`. c-ares 1.11.0's compiled hardened count reaches, within **3,680 + 2,011 · z.toNat** steps of the x86
model, a state that holds the value the count returns. Here z is the index of name's first zero byte; `hzero` and `NoZ name fn z`
are among the premises, and 0 ≤ z < Ln. Axioms: propext, Classical.choice, Quot.sound. A closed instance exists
(ClosedKjStepsZ.lean, bf-1329), so the premises can be met together.
`cares_steps_z_le` compares it with row 1020's bound, 2,286 + 2,011 · Ln, on the same premises. The bound in z is never above that
bound, and `cares_steps_z_tight` shows it is 617 below it at z = Ln - 1. Each further cell between the zero and the capability's
end takes 2,011 more steps off.

Limits: row 1020's stand (the steps counted are T's output's; clang -O0 and T are trusted; a step is one instruction of the Lean
x86 model, not a time). The bound says nothing of the machine's memory besides the answer. The checker is StepsCheckZK as of
028b546c: it was edited once after the pin (addendum 1).

## Scores
| id | prediction | score | evidence |
|---|---|---|---|
| NZ1 | labelsZ accepts the 11 claims, by the kernel, at the first build that checks them; StepsCheckZK.lean not edited from e856092e | **FIRST HALF HOLDS, SECOND REFUTED** (addendum 1, before any build). `kj_labelsZ` is green at its first build (bf-1328). StepsCheckZK.lean was edited once, by mk_zk3.py (028b546c): startZ could not accept a start with no dst. | bf-1328; addendum 1 |
| NZ2 | startZ on the main code, 2 words, dst positions 2 and 3: some (38, 0, 0) | HOLDS on the checker after addendum 1's edit: `kj_startZ` green (bf-1328). On e856092e's checker it is refused, as addendum 1 predicted from reading: SZ1, `kz_start` red at exactly its line (bf-1325, EXIT=1, 1 error). | bf-1325, bf-1328 |
| NZ3 | the bound 3,680 + 2,011 z on exactly row 1020's premises; ZP from hz0, hzL, hzero by a zero-word lemma without a disjointness part | HOLDS. premises_same.py cares-z: EQUAL (1,406 characters each); its near miss `cares_count_x86j_value` DIFFERS (1,294). `kj_startZP` takes ZP from `S2BZ.kj_zero_word` (KjZeroStart.lean); its dst clause holds of no cell, because the dst length is 0. | bf-1328; premises_same.py |
| NZ4 | the top theorem on the three axioms | HOLDS: `cares_count_x86j_steps_z` on [propext, Classical.choice, Quot.sound]. | bf-1328 |
| NZ5 | CZ1 [6], CZ2 [1, 3], CZ3 [1], CZ4 [4], CZ5 [0], CZ6 [3], label by label | HOLDS: all six `refusedZ` lists proved by the kernel exactly as named (X86KjStepsZCtl.lean). | bf-1328 |
| NZ6 | 3,680 + 2,011 z <= 2,286 + 2,011 Ln for every z < Ln; 617 below at z = Ln - 1 | HOLDS: `cares_steps_z_le` (with the 617 added on the left) and `cares_steps_z_tight` (equality at z = Ln - 1), on [propext, Quot.sound]. | bf-1328 |
| NZ7 | at most 8 builds from the first after the pin to the top theorem, controls and start lemma included | HOLDS: 4 (bf-1325 SZ1's red, bf-1326 the edited checker with the probe, bf-1327 strlcpy on it, bf-1328 the start lemma, instance and controls in one). The closed instance, bf-1329, is a fifth, beyond the pin. | logs |
| SZ1 | ZKStart on e856092e's checker: kz_lead green (38, 6 words), kz_start red, 1 error, at kz_start | HOLDS: EXIT=1, 1 error, at ZKStart.lean:23 (kz_start, a kernel declaration mismatch); no error at kz_lead. | bf-1325 |
| SZ2 | mk_zk3.py, counted, in place; StepsCheckZK green at its first build, 4 NSZK axiom lines within the three | HOLDS: 5 counted replacements (startZ's docstring and condition, cheap_mainZ's obtain and its two dst premises, the header). Green at the first build; the 4 lines on the three axioms. | bf-1326 |
| SZ3 | ZKStart green whole; ZKBaseline (strlcpy on NSZK) unchanged, sv_startZK included | HOLDS: bf-1326 EXIT=0. bf-1327 EXIT=0 on the same file (sha256/16 9fcf699025d1a2b0, as in bf-1315), 3,161 log lines as in bf-1315. | bf-1326, bf-1327 |

## What the instance is made of
- probes/steps2/mk_kj_steps_z.py writes X86KjStepsZ.lean and X86KjStepsZCtl.lean. It reads the claims, the bound's terms and
  each control's text from cares_zk_claims.out. It reads the main code's word count, price, word places and the dispatcher's word
  count from X86KjSteps.lean (`kj_start`, the DriverCall list, `kjPL`), and row 1020's bound from the same file. It asserts each
  read value against the others (the price, a, rz, the word and machine bounds). It splices the top theorem from row 1020's text
  by counted replacements: the premises are copied, not retyped.
- Brownfield/S2B/KjZeroStart.lean: `one_cell` and `kj_zero_word`, SvZeroStart's zero-word lemma for one region.
- probes/steps2/mk_kj_closed_z.py: ClosedKjStepsZ.lean, by substitution in row 1020's ClosedKjSteps.lean.
- Footprints (the guard): at most 0.60 GB (StepsCheckZK) and 1.21 GB (ZKBaseline); X86KjStepsZ 0.36 GB.

## The finding (addendum 1)
PRICE-STEPS-Z-K addendum 4 said "the start needs nothing new" for a claim with no dst. It read `mainZ`, which marks no dst word
past main's words. It did not read `startZ`'s test of the CALL's words, which asked for dbase and dlen at the claim's dst positions.
Item 3's control (ZKItem3.lean) checks `chkZ` on fragments and never reaches startZ. The new probe ZKStart.lean reaches it.
