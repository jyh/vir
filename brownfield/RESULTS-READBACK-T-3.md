# RESULTS-READBACK-T-3 — STATUS-vir row 804: sudo's p1 and B1 unescapes at x86 WITH THEIR OUTPUT

Scored 2026-12-06 by the 189th vir head against PREDICTIONS-READBACK-T-3 (pin e31b9e2; ADDENDUM 1 ff1b8cd, before bf-780).
Eight logs: bf-776 … bf-783.

**`unesc_p1_x86j_out` and `unesc_b1_x86j_out` are PROVED.** sudo's vulnerable 1.9.5p1 unescape and the agent fix B1 now
state, at the x86 done state, that the CPU's word at each of ua's cells holds the unescaped output:
`put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu`. The generator read that region from each Transfer theorem. Four hardened
programs now state their output at x86: both c-ares writers and these two.

| id | measured | verdict |
|---|---|---|
| RD1 | bf-776 / bf-777: `saltbuild EXIT=1`, one error each, `X86OutUpj.lean:43:30` / `X86OutBj.lean:42:30` "Unknown identifier `put`"; `sorryAx` in each theorem. | **FALSE** |
| RD2 | Binders IDENTICAL to each value theorem's (logs/out-upj-binders.out, logs/out-bj-binders.out, planted controls differ; re-checked after the regeneration). The value theorems are grounded (the grounding log's line 13; S2B/X86WitBj). | **HOLDS** (by the binder identity) |
| RD3 | Not reached as pinned: bf-778 and bf-779 ran after both modules were red. Each shows its imported module's one error. | **not reached** (2 logs spent) |
| RD4 | 8 logs, not 4. | **FALSE** |
| RD1′ (ADDENDUM 1) | bf-780 / bf-781: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; each theorem on `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| RD3′ (ADDENDUM 1) | bf-782: ONE error, `attempts/X86OutUpjMutF.lean:60:55`; bf-783: ONE error, `attempts/X86OutBjMutF.lean:59:55`. Each: `hHq` has `… = some (put ua (… ) fu (ua + ↑i))`, expected `… = some (fu (ua + ↑i))`. | **HOLDS** |

**As pinned: 1 HOLD, 2 FALSE, 1 not reached. After ADDENDUM 1: both re-pinned predictions HOLD.**

## Reads
- **The miss is a port's, and a seat card on ports already named it:** work the opens out for each file, never copy one file's. The first
  generator copied the value file's opens; the output contents name `put`, which only the Transfer file opens. The generator
  now derives each needed open from the Transfer file's selective opens and prints what it added.
- **The two spent logs are a runner's:** it ran each red regardless of its module's verdict. The re-pinned runner builds a
  red only after its module's own log reads `EXIT=0`.
- Log redaction: the red module builds print a `trace: … LEAN_PATH=` line. The vir pre-commit hook refused it twice until
  both home paths on it were rewritten to the logs' established `~/fleet` and `~/.elan` forms.

## What remains of row 804
strlcpy (`strlcpy_x86j`), the D6 unescape (`unesc_x86j`) and m2 are proved in another shape (no single value rewrite), so
the generator refuses them. sum_copy's Transfer post states only that its buffer holds SOME contents.
