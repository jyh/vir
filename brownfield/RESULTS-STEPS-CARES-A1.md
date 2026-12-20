# RESULTS-STEPS-CARES-A1: how soon agent A1's text of c-ares 1.11.0's count returns (STATUS-vir row 1022)

Scored 2026-12-20 by the 308th vir head against PREDICTIONS-STEPS-CARES-A1.md, pinned at 035f14f7 (06:41:27 -0800) with its price and
claims model, before any line of the generator (made after it by a script in the seat kit). Every build is
judged by its `saltbuild EXIT` line.

**In one line.** On exactly the premises of `cares_count_a1_x86j_value_reaches` (TotalKA1j.lean; compared in the two FILES by
premises_same.py's pair (`a1`: EQUAL; its near-miss control, the value theorem, DIFFERS)), agent A1's text of the count (object-CARES/cares_count_a1.c), compiled from T's hardened
term, reaches within **1,669 + 2,011 · Ln** steps of the x86 model a state that holds the value it returns
(`cares_count_a1_x86j_steps`, Brownfield/S2B/X86KA1jSteps.lean:69, bf-1292; rebuilt at bf-1297 after the read of rows 1018-1020, F7). The same rate as c-ares 1.11.0's own count (row 1020's
2,011: the loop is the same code), and a start 617 steps lower (its tail reads no `*(p - 1)`). Axioms: propext, Classical.choice,
Quot.sound. The code is T's reading of clang -O0's output, and T and clang are trusted.

## What is proved
| theorem | build |
|---|---|
| `ka1j_labels` (StepsCheckK accepts the 10 claims), `ka1j_start` (`some (38, 0, 0)`) | bf-1292, [propext] |
| `ka1j_cheap`, `cares_count_a1_x86j_steps` | bf-1292, three axioms |
| `ka1j_kx1`, `ka1j_kx2`, `ka1j_kx3` (the controls, each `refusedK … =` the model's list) | bf-1293, [propext] |
| `cares_count_a1_x86j_steps_at` (ClosedKA1jSteps.lean, mk_closed_steps.py's new `a1` mode from ClosedKA1j.lean) | bf-1294, three axioms |

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| KA1 | the 10 claims accepted at the first build that checks them; no checker line edited | **HOLDS** | bf-1289 (the first build) printed `ka1j_labels` on [propext]: accepted there; its 3 errors were elsewhere (KA6); bf-1292 EXIT=0; the four StepsCheck files unchanged since 035f14f7 |
| KA2 | `startL` = `some (38, 0, 0)` | **HOLDS** | `ka1j_start`, bf-1292 |
| KA3 | within 1,669 + 2,011 · Ln, on exactly the reaches theorem's premises | **HOLDS** | bf-1292; premises_same.py `a1` (c459027f): EQUAL (1,439 characters), the near miss DIFFERS (1,327) |
| KA4 | the three axioms for the top theorem and the closed call | **HOLDS** | bf-1292, bf-1294 |
| KA5 | the closed call green | **HOLDS** | bf-1294 EXIT=0 |
| KA6 | at most 4 builds from the pin to the closed call | **HOLDS, at the limit** | 4: bf-1289 (EXIT=1, below), bf-1292, bf-1293, bf-1294 |
| KA7 | KX1 [6], KX2 [0], KX3 [2, 3] | **HOLDS** | bf-1293, each by the kernel |
| KA8 | the same rate as row 1020's count, a start 617 lower | **HOLDS** | 2,011 in both statements; 2,286 - 1,669 = 617 (X86KjSteps.lean:70, X86KA1jSteps.lean:69) |

8 of 8 hold.

## The red on the way (bf-1289, EXIT=1, 3 errors at X86KA1jSteps.lean:70 and :89)
The generator was mk_kj_steps.py's text with KA1j's names, and it kept Kj's `open Brownfield.CK (cntK)`; A1's count is
`Brownfield.CRA1.cntA1` (X86KA1j.lean:16), so `cntA1` in the copied premises was an unbound name (Lean's auto-bound implicit made it a
variable of unknown type: "Function expected"). The premises comparison passed, because it compares TEXT, and the text was equal: a
text comparison cannot see what a name resolves to. The opened-name census passed too (it looks for collisions, not for a missing
open). The fix is a named replacement in the kit's generator script; bf-1289's log is kept.

## Limits
As rows 1020 and 1021: bounds in Ln, upper bounds at the worst cycle, nothing measured on the machine; C5's 88 runs used at most
0.762 of this bound, and on the CVE's case A1's text counts one more than 1.11.0's, in the run and in its C model alike.

## Erratum (the follow-up read's F12)
KA8's numbers stand; its cause was half right. The tail after the loop costs 638 less (1,512 against 2,150), but the start is only
617 lower: label 1's claim is set, in A1's table, by the loop's own path (1,533, before its first advance), not by the exit. That is
also why the price page's estimate (1,607 at label 0, from the exit path) was 21 low.
