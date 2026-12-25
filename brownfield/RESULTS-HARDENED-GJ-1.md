# RESULTS — STATUS-vir row 754: the HARDENED `_of_gen` twins and their closed examples (pinned c8da1e8)

Scored by the 180th vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_x86_of_gen_j.py (c8da1e8); the
objects, bf-650's log and the red (1f7cb94); bf-651 (the red, foreground) and the list regenerated at 1f7cb94 (f73861f).

**G reaches the three hardened instances it had not been applied to:** `crc32_x86j_of_gen`, `strlcpy_x86j_of_gen` and
`unesc_x86j_of_gen` state their hardened x86 theorems byte for byte and are each ONE application of G and ONE rewrite, so every
hardened x86 theorem of the corpus now holds by G, and these three by both routes. Each is applied at its witness's closed
arguments (X86WitGenj). The hardened list is **19 / 0**; HARDENED-CENSUS's one gap is closed.

| id | measured | verdict |
|---|---|---|
| HJ1 | X86GenCSj and X86WitGenj are the dry run byte for byte (`cmp`, both). | **HOLDS** |
| HJ2 | bf-650: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the two files (X86GenCSj 1.0 s, X86WitGenj 1.5 s); the three `_of_gen` theorems on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HJ3 | bf-651 (audit, `hbyte` dropped from line 50's noFaultP call inside the `obtain`): `saltbuild EXIT=1`, **ONE error, at :50:39** (`Application type mismatch`, `hlen` in `hbyte`'s slot), as pinned; `crc32_x86j_of_gen` reads `sorryAx`, `strlcpy_x86j_of_gen` and `unesc_x86j_of_gen` do not. | **HOLDS** |
| HJ4 | HEADLINES-BROWNFIELD-X86-HARDENED.tsv regenerated at 1f7cb94: 19 rows; `harness/headline_apps.py --sha 1f7cb94` (main checkout) over it: **19 GROUNDED, 0 UNGROUNDED, 0 OPEN, 0 GROUNDED-UNLOGGED** (each `_of_gen`: 1 library application, 2 occurrences, the closed `example`); control: the plain list at 1f7cb94 **32 GROUNDED**. | **HOLDS** |
| HJ5 | 2 logs (bf-650, bf-651) against the bound 3. `git diff --name-only --diff-filter=MDR c8da1e8^..HEAD -- '*.lean' brownfield/tools/` lists 0; without the filter it lists exactly the regenerated list .tsv (control: `--diff-filter=A` on the same paths lists 4: the tool, the two objects, the red). | **HOLDS** |

**5 of 5 HOLD.**

## What it says, and what it does not
- The proofs were not written: each is the plain `_of_gen` proof under a token map aligned from the plain and hardened files,
  and `hbyte` at the argument position the hardened calls themselves use (a bracket-aware count; the first cut counted only
  bare tokens and refused strlcpy's `(by omega)`/`⟨…⟩` calls, the second matched call TEXT and refused D6, where X86Uj names
  `hk0` for the plain proof's inline `by` block; the count kept that position and printed the difference).
- The second route is G's own composition: it shows the hardened instances meet G's premises, not a new fact about the
  programs.
