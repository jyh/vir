# PREDICTIONS-STEPS-Z-PACKED — a count of NULs, for a step bound in the bytes that packed strings hold (STATUS-vir row 1034)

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
