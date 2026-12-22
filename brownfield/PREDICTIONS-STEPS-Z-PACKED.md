# PREDICTIONS-STEPS-Z-PACKED — a count of NULs, for a step bound in the bytes that packed strings hold (row 1034)

Written 2026-12-21 by the 313th vir head, before any Lean of it exists. It follows PRICE-STEPS-Z-PACKED.md, route B. This page pins part (1), the
assumption ZN and its lemmas; the later parts are pinned here by addenda, each before its first build.

## Part (1), the module `Brownfield/ZeroCount.lean`
`nul m p k`: the src cell at the claim's index + k has a low byte 0, as the test reads it. ZN m p nz, for the tracked words p of StepsCheckZK (`LP`):
the Z cells from the index are in the src capability; at least x of them are `nul`; the first nz are inside the Z and are not `nul`; and no dst cell
has the address of any of the Z. The lemmas:

| lemma | says |
|---|---|
| `ZN.le` | nz + x ≤ Z |
| `ZN.past_nul` | the index one up, Z one down, and x one down: ZN holds with nz one down. Nothing is asked of the cell that is dropped |
| `ZN.past_byte` | the same with x kept, if 1 ≤ nz |
| `ZN.learn` | if 1 ≤ x and the cell at nz is not `nul`, ZN holds with nz + 1 |
| `ZN.store` | a store into the dst capability leaves ZN |
| `ZN.weaken` | a smaller nz and a smaller x |

## Predictions
- **PZ1.** Each lemma holds as the table says, with no premise beyond those named and the equations of the unchanged words. If a premise has to be
  added, PZ1 is false and the page says which.
- **PZ2.** Green within 3 builds, the reds counted.
- **PZ3.** Each on propext, Classical.choice and Quot.sound at most.
- **PZ4 (the premises are needed).** Two closed counterexamples, proved in the file: `past_byte` without 1 ≤ nz is false, and `learn` without 1 ≤ x is
  false.
- **PZ5 (not vacuous).** A closed memory of two packed strings, "a" and "b", meets ZN with x = 2, Z = 4, nz = 1; and `past_byte`, `past_nul`, `learn`
  and `past_byte`, `past_nul` in that order take it to x = 0, Z = 0.

## Stop rule
The price page's: if parts (1) and (2) are not green in 10 builds, stop and write why.

## Addendum 1 (2026-12-21, the 313th head, after part (1), before the lemmas below are built): how part (2) uses ZN
Read in StepsCheckZK.lean before this was written: its rules, its outline, and the statements around ZP. The proofs of `chkLetZ_sound` and `chkZ_sound` were not read.

**What a loaded word may say.** `AVZ.Holds p v w` speaks of the tracked words only, not of the memory, because a store may come between the load of a byte
and its test. So "this word is the cell at index + c" cannot be said there. The tracked words get a ghost field f : Nat → Bool, chosen at the label's entry as
`nul m p`, and the assumption carries `ZF m p f`: for each k < Z, `nul m p k = f k`. A store into the dst keeps it. The three forms become equivalences:
- `cz c`: if c < Z, the word's low byte is 0 iff f c;
- `zw c`: if c < Z, the word is 0 iff f c (the `sext` of `cz c`);
- `zt n c`: if c < Z, the word is the truth value of (n xor f c).

**What changes in the rules, against StepsCheckZK.**
1. The threshold zx goes, and with it Z-CALL (ii) and `neverZ`: ZN with x = 0 asks for no zero, so it can be assumed at every x.
2. nz is a number carried beside the box by chkZ and chkLetZ and handed to the let's continuation.
3. Z-TEST: where a `zt n c` test came out as "not a NUL", c = nz, and the box has 1 ≤ xl, nz becomes c + 1 (`ZN.learn`). Nothing is learnt otherwise.
4. Z-KNOWN: the box's Z low end is raised to nz + xl (`ZN.le`).
5. Z-CALL: a callee c cells further needs its x at most the caller's less (c - nz), its own nz at most nz - c, and Z less c (`ZN.steps` below).
6. A claim (`EntZ`) has its nz; the model's table is on the price page.

| lemma, in ZeroCount.lean | says |
|---|---|
| `ZN.steps` | c cells further, with x' + (c - nz) ≤ x and Z' + c = Z: ZN holds with nz - c |
| `ZN.steps_le` | under the same x', c ≤ Z: the Z' of a call exists |
| `ZF.store` | a store into the dst capability keeps `ZF m p f` |

## Predictions
- **PZ6.** The three lemmas hold as the table says, green within 2 builds (bf-1346 on), the same axioms.
- **PZ7.** Part (2) needs no lemma about the memory beyond part (1)'s and these three. (Scored when chkZ_sound is green.)

## Addendum 2 (2026-12-21, the 313th head, before StepsCheckZN is written): a smaller route than Addendum 1's
The proofs were read now. `chkLetZ_sound` and `chkZ_sound` use the box and ZP only through named lemmas, so what is known of the cells can go INTO THE BOX:
the box gets nz, and `InZ` says that the first nz cells are among the Z and f is false there. That is a fact about the ghost, not about the memory, so a store
does not touch it. Then nz need not be threaded (Addendum 1's rule 2 is not needed), and the threshold and Z-CALL (ii) stay as they are (its rule 1 is not needed).
- `ZP m p` := `ZN m p 0` and `ZF m p f`. With `InZ` it gives `ZN m p nz`.
- Z-TEST learns if c = nz and c + 1 ≤ the box's Z low end; Z-KNOWN raises that end to nz + xl.
- Z-CALL (i) asks for c ≤ Z's low end, the callee's nz at most nz - c, and its x at most the caller's less (c - nz). Z-CALL (ii): f false, the callee's nz ≤ its Z.
- **Correction to Addendum 1:** `zw c` needs a second clause, that a word that is not 0 has a low byte that is not 0; without it the `sext` step is false (0x100).

**PZ8.** `StepsCheckZN.lean` is StepsCheckZK.lean by a script of counted replacements (`probes/steps2/mk_zn.py`), and the texts of `chkLetZ`, `chkZ`,
`chkLetZ_sound` and `chkZ_sound` are not changed by it. **PZ9.** Green within the stop rule: 10 builds in all, 3 spent.

## Addendum 3 (2026-12-21, the 313th head, before any claim is written in Lean): part (3), the claims of the unescape loop
`probes/steps2/mk_ujn_steps.py` writes `Brownfield/S2B/X86UjStepsZ.lean` from `unesc_zn_walk.out` (each label's a and nz, and the rate) and bf-1270.log (the
main code's words). The label's words: x is word 4, the strings left (word 2 at label 0), the index word 6 (none at label 0), from's base and length words 10
and 11, user_args' words 8 and 9. Labels 11, 14, 17 and 18, the tail, assume nothing: threshold -1, rate 0, and x is word 0, the label itself. The box of x
starts at 1 but for labels 0, 1 and the tail; the box of Z is full, and Z-KNOWN raises it.
- **PZ10.** The checker accepts the 19 claims (`ujn_labels`) at its first evaluation, by the kernel, with size and k left variables, no line of StepsCheckZN
  changed.
- **PZ11.** `ujn_start`: the main code reaches label 0 at a price of 90, with k as x.
- **PZ12 (it can refuse).** Rate 19,186 in place of 19,187: false. Label 0's a less 1: refused at label 0 and nowhere else. Z-TEST off: false.
- **PZ13.** The three standard axioms at most, and green within 3 builds.

## Addendum 4 (2026-12-21, the 313th head, before it is written): part (4), the x86 theorem
Z := the last NUL's index + 1, `(zs.getLast hne).toNat + 1`, where zs are the argument ends of the theorem's own premise `Seg fr Lf ff 0 zs`: the bytes that
the k arguments and their NULs occupy. `probes/steps2/mk_ujn_x86.py` writes `Brownfield/S2B/X86UjStepsZT.lean` from X86UjSteps.lean's theorem by counted
replacements, and the closed call from ClosedUjSteps.lean's.
- **PZ14.** `ujn_startZP`: ZP at the start, on the premises of `unesc_x86j_steps`, none added.
- **PZ15.** `unesc_x86j_steps_z`: on exactly the premises of `unesc_x86j_steps`, compared as text, the machine holds the value within **19,271 + 19,187 Z** steps
  of the x86 model (90 + 19,178 + the 3 steps that every instance adds).
- **PZ16.** The closed call `unesc_x86j_steps_z_at`, on the closed arguments of `unesc_x86j_steps_at`: from's length 16, one argument that ends at 1, so Z = 2.
- **PZ17.** The three standard axioms at most; green within 4 builds.

## Addendum 5 (2026-12-21, the 314th head, who read row 1034 as a non-author; before the Lean below is built): an erratum, and a closed call that is packed
**Erratum to PZ16.** "from's length 16" is wrong: in that call from has 2 cells and user_args 16 (the theorem's order is Lu, Lf). So Z = Lf there, the bound in the
buffer's length is 22,121 + 19,187 * 2 = 60,495, and the call holds one argument: it does not show that the premises can be met where the strings are packed and
the buffer is longer than they are.

`Brownfield/S2B/ClosedUjStepsZ2.lean`, by hand: the closed store of X86WitSf with the roles exchanged. from is the 16 zero cells, user_args the 2 cells at the other
region; size 2, k 2, the argument ends 0 and 1 (two empty arguments, back to back), so Z = 2 and Lf = 16. The start state is X86WitSf's (`driverCall_sc`), the code
facts are those of the program at size 2, k 2, evaluated by the kernel.
- **PZ18.** `unesc_x86j_steps_z_packed_at`: no premise, at most **57,645** steps. `unesc_x86j_steps_packed_at`, row 1017's theorem on the same arguments: at most
  **329,113**. Both numbers are in the statements.
- **PZ19.** The three standard axioms at most; green within 3 builds.
- **PZ20.** The read's corrections to three headers and two docstrings (F1, F3, F4) change no declaration: with comments taken out, StepsCheckZN.lean, X86UjStepsZ.lean and
  ClosedUjStepsZ.lean are the texts of d950e056; each is written by its script, and all are green again.

## Addendum 6 (2026-12-21, the 315th head, row 1042's rest; before the Lean below is built): closed calls whose strings are not empty
Every closed call so far that has a buffer longer than its strings has EMPTY strings. `Brownfield/S2B/ClosedPacked.lean`, by hand, has one store and one machine for five programs: 16 cells that hold "a", NUL, "b", NUL and
12 times "x", and 4 zero cells. The cells behind the strings are not zero, so nothing in the calls can rest on a clear buffer.
- **PZ21.** No premise is left in any of the six, and the bounds stand in the statements: sudo's loop, "a" and "b" packed, size 4, Z = 4 and Lf = 16: **96,019**, and by row 1017's theorem at the same call **329,113**.
  strlcpy, "a", dsize 4: **21,799** (the buffer's length would give 71,059). The c-ares counts on "a": hardened **5,691** (34,462), agent A1's hardened **5,691** (33,845), not hardened **5,178** (31,555).
- **PZ22.** `packed_values`, by the kernel: sudo's loop answers that the text fits, and all three counts of "a" are 3.
- **PZ23.** The three standard axioms at most; green within 4 builds. If it fails, it fails first at the store (`HF_lookup`) or at `packed_values` (a function by well-founded recursion does not run in the kernel), not at a call.
*bf-1373 (red, 4 errors): not where PZ23 said. A `by` block broken over two lines inside `segP`, and `vT` without its namespace. The store, the machine and four of the six calls passed. Two sentences of Lean changed; built again as bf-1374.*
*bf-1374 (red, 1 error): all six calls pass, each on the three axioms. `packed_values` asked the kernel to decide an equality of two answers, which has no decision procedure; it goes by the length now. Built again as bf-1375.*
