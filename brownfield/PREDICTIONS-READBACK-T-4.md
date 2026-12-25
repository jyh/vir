# PREDICTIONS-READBACK-T-4 — STATUS-vir row 804: strlcpy and sudo's D6 unescape at x86 WITH THEIR OUTPUT (pinned before the builds)

Written 2026-12-06 by the 189th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-784 … bf-787.** The objects are
committed with this file.

## The source, and the generator's extension
strlcpy's and D6's x86 theorems mirror G's proof by hand, so they carry no single value rewrite. Their hardened `_of_gen` twins
(S2B/X86GenCSj.lean, row 754) state the same theorems byte for byte by ONE application of G and ONE rewrite. They are the
source here. tools/mk_x86_out_gen.py is extended for that file, three ways:
- the docstring immediately before the theorem;
- a Transfer call containing `(by omega)`;
- the section-local opens (X86GenCSj has one `section` per twin).
The earlier modes regenerate byte for byte: X86OutUpj.lean and X86OutBj.lean, `cmp` 0. Its printed captures:
- strlcpy: `svj_value_typed … hds (by omega) …` (S2B/TransferSvj.lean); output `d`, `Ld` cells, contents
  `cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd`; old contents `fd`; open added `open Brownfield.SL (cpy)`.
- D6: `uj_value_typed …` (S2B/TransferUj.lean); output `ua`, `Lu` cells, contents
  `hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat`; old contents `fu`; open added `open Brownfield.SD (hOfP)`.

## The objects
`Brownfield/S2B/X86OutSvj.lean` (`strlcpy_x86j_out`, 63 lines) and `Brownfield/S2B/X86OutUj.lean` (`unesc_x86j_out`, 63 lines).
Reds: `attempts/X86OutSvjMutF.lean` and `attempts/X86OutUjMutF.lean`, each claiming the old contents; read-back line 57 in
each.

## Measured before the pin
- Binders IDENTICAL to the twins' (logs/out-svj-binders.out, 1,542 characters; logs/out-uj-binders.out, 1,598), each with a
  planted control that DIFFERS.
- The twins are applied at their witnesses' closed arguments (X86WitGenj; RESULTS-HARDENED-GJ-1, HJ4 "19 GROUNDED").

## Predictions
| id | prediction |
|---|---|
| RE1 | bf-784 `Brownfield.S2B.X86OutSvj` and bf-785 `Brownfield.S2B.X86OutUj`: each `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, the theorem on a subset of `[propext, Classical.choice, Quot.sound]`. |
| RE2 | Each output theorem is grounded by its twin's closed application (the binder identity above). |
| RE3 | Each red is built ONLY after its module's log reads `EXIT=0`. bf-786 `attempts/X86OutSvjMutF.lean` and bf-787 `attempts/X86OutUjMutF.lean`: each ONE error at **57:55** (`hHq`), the Transfer contents against the old contents. |
| RE4 | 4 logs. |

## Not in this pin
m2 (`unesc_m2_x86j` returns `valOf w`, no value rewrite) and sum_copy (its Transfer post states only SOME contents) remain.
