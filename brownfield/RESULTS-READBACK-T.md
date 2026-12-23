# RESULTS-READBACK-T — STATUS-vir row 803: a generic read-back, and c-ares 1.11.0's writer at x86 WITH ITS OUTPUT

Scored 2026-12-06 by the 189th vir head against PREDICTIONS-READBACK-T (pin 76be9cc). Three logs: bf-771 (the declared probe,
before the pin), bf-772 (the application), bf-773 (the red).

**`Brownfield.S2BX.cares_p1_x86j_out` is PROVED at its first build.** It is the first hardened x86 theorem that states a
program's OUTPUT. For c-ares 1.11.0's hardened writer: every terminating source run is matched by an x86 run whose done state
returns `retC (enc s)`. In that state the CPU's 8-byte word at each of q0's cells holds the encoded name,
`put q0 (enc s).1 fq`. The value-only theorem it extends states the return code alone.

| id | measured | verdict |
|---|---|---|
| RB1 | bf-772: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; `cares_p1_x86j_out` on `[propext, Classical.choice, Quot.sound]` (log line 2875). | **HOLDS** |
| RB2 | The binders are `cares_p1_x86j_value`'s verbatim (logs/out-ej-binders.out, measured before the pin; a planted control differs). So its closed application, `cares_p1_x86j_mainP` (HARDENED-SUMMARY row 740), discharges every hypothesis of the new theorem. | **HOLDS** (by the binder identity) |
| RB3 | bf-773: `saltbuild EXIT=1`, exactly ONE error, `attempts/X86OutEjMutF.lean:62:55`: "Application type mismatch … hHq has type `… = some (put q0 (enc (bsR name fn z 0)).1 fq (q0 + ↑i))` but is expected to have type `… = some (fq (q0 + ↑i))`". 0 in the other order. | **HOLDS** |
| RB4 | 3 logs (bf-771 … bf-773), against the bound of 4. | **HOLDS** |

**4 of 4 HOLD.**

## Reads
- **The red is semantic.** Claiming the region's OLD contents fails at exactly one place: the final store's cell holds the
  encoded byte, which the read-back carries to the CPU. Nothing earlier in the proof depends on the claimed value.
- **What the chain is now:** G_mem (row 800), then `wj_value_typed`'s store half (the writer's Transfer stage, unchanged since
  row 738), then the two generic read-back lemmas. The writer's per-program Lean added here is the generated 68-line file. Its
  proof carries the value theorem's G application and adds 9 lines.
- **The same three steps serve row 801** for the whole's `*bufp`, `*buflenp` and heap, given the whole's Transfer stage.
- **Not done here:** the other memory-writing hardened programs (the 1.12.0 writer, strlcpy, sum_copy, the unescapes). Each
  is the same generated edit on its own x86 file, once its Transfer stage states the store, as the writers' do.
