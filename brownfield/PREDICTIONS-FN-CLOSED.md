# PREDICTIONS-FN-CLOSED: the `_fn` theorems at a closed call (STATUS-vir row 998)

Written 2026-12-19, before any Lean of this row was given to the compiler.

The 27 theorems `…_fn` of row 997 ask for a start state with the scalar arguments as words behind the capabilities. The old closed calls have no such state, so their premises were not shown to be met together.

**The plan.** One generic lemma: from any start state of an old call, with words ρ₀ at env0, another one with ρ₀ and then xs, env0 being lower by 8 bytes for each new word; the words are written into ENV, which the layout keeps apart
from the stack, the buffer, the control block and every live cell. `closed_call` gets a clause for it, and a script writes the 27 calls from the 27 old ones, with the scalars of the old call as xs.

| id | prediction |
|---|---|
| FN1 | The lemma needs nothing but the old call, the layout's own conditions, and 8 bytes of ENV free for each new word. Less than 130 lines, no program named. |
| FN2 | 27 closed calls, the three standard axioms, no premise left; the scalars are the old call's. And one for `crc32_x86_fn_steps`, 28 in all. |
| FN3 | Decided anew: the room alone, two premises each (three for none: the two tight theorems of c-ares have no scalar). |
| FN4 | All files build in under a minute, no process over 6 GB. |

| control | the change | must fail in |
|---|---|---|
| FY1 | the scalars in another order than the theorem's | the kernel, at the first environment |
| FY2 | the lemma without the condition that ENV has room for the new words | its proof, at the layout's `envlo_le_env0` |
