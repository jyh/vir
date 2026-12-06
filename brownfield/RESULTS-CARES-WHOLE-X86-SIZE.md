# RESULTS-CARES-WHOLE-X86-SIZE — STATUS-vir row 799: the whole's compiled size and its typed lift, by evaluation

Scored 2026-12-06 by the 189th vir head against PREDICTIONS-CARES-WHOLE-X86-SIZE (pin f6aa264; ADDENDUM 1 f128018, before
bf-768). Two logs: bf-767 (probe 1) and bf-768 (probe 2). Errors, counted in both orders and by plain `grep -c error`: 0 in each
log; `sorry`: 0.

**The whole's compiled x86 code is 23,001,894 bytes: 23.6× hardened adler's 973,681.** Its one table body holds 1,534,504
instructions, 23.4× adler's 65,651. The typed lift is accepted by the checker, by evaluation.

| id | measured | verdict |
|---|---|---|
| Z1 | bf-767: `saltbuild EXIT=134`. The second `#eval` aborted: `deep recursion was detected at 'interpreter'`, in the generic context builder's byte sum (`List.sum`, a right fold), 1,290,362 frames deep. | **FALSE** |
| Z2 | Not reached at bf-767: the `#eval` that would print it aborted. The same numeral is Z7's, below. | **not reached** |
| Z3 | bf-767's first `#eval` printed `(false, true, false)`: the argument type is not `tunit`; the checker ACCEPTS the four-cap typed lift; it refuses the `tunit` lift. | **HOLDS** |
| Z4 | 23,001,894 / 973,681 = 23.62×, above the pinned band of 5.0× to 12.0×. | **FALSE** |
| Z5 | 2 logs, not 1; within the bound of 2. | **FALSE** (bound kept) |
| Z6 | bf-768: `saltbuild EXIT=0`, 0 errors in both orders. | **HOLDS** |
| Z7 | CONTROL: adler's pieces print `((19, 219), (83, 1189), [(65651, 972273)])` and total **973681** = X86WitAdj's `bytesAdj_eq`. The stack-safe sum equals `S3.bytes` where `S3.bytes` can be evaluated. | **HOLDS** |
| Z8 | The whole's pieces print `((19, 219), (195, 2842), [(1534504, 22998833)])`: one body of 1,534,504 instructions, at least bf-767's 1,290,362. | **HOLDS** |
| Z9 | Total **23001894** > 11,684,172 (12× adler). The mean instruction is 14.99 bytes (adler's body: 14.81). | **HOLDS** |
| Z10 | bf-768 was the bound's second and last log. | **HOLDS** |

**6 HOLD (Z3, Z6–Z10), 3 FALSE (Z1, Z4, Z5), 1 not reached (Z2).**

## Reads
- **Z4's band was too low by half.** It scaled the TL ratio (5.73×) and the state-projection ratio (11.2×). The instruction
  ratio is 23.4×. Why the lowering grows faster than either is NOT measured here.
- **Z1 is the size finding's first form.** The generic sizer sums with a right fold, so evaluating it on this program
  needs a stack deeper than the interpreter's. The kernel's `decide` over the same sum is not measured. What is
  measured near it: a TRUE `decide +kernel` of adler's exact count (973,681 bytes) closes under `maxHeartbeats 4000000`
  (X86WitAdj); a FALSE one over sudo B1's 488,554-byte program aborted with `Stack overflow`, EXIT=134 (bf-693,
  PREDICTIONS-SUDO-B1-X86J-3 ADDENDUM 1). The whole's count is 23.6× the TRUE case that closed.
- **Z3 measures stage 1's verdict only by evaluation.** The kernel's `checkT_sound … (by rfl)` on this term is not run.
- bf-767's log is committed trimmed (tools/trim_stacktrace_log.py): 3,599 of 1,293,953 lines. Its marker line gives the
  original's 126,843,579 bytes, its sha256, and every frame symbol's count.
- The builds' wrapper stamps: bf-767 11,096 ms, bf-768 6,457 ms, start to end (the queue included).

## What this changes
PRICE-CARES-WHOLE-X86 ADDENDUM 1 re-prices option M's witness row from these figures.
