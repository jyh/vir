# STATUS-vir row 521, step 3: the code's byte count at a free a — scored (PREDICTIONS-TARGET-B3, -B4, -B5)

Scored 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. Each predictions file was committed before its build file
(B3 baa63ca → FreeAProbe 19eb951; B4 7a3de76 → FreeAProbe2 1df82c7; B5 b4af5b4 → ConcreteEveryA2 6d01b5b). The writer is
also the builder. **A non-author read is OWED.**

| id | measured | verdict |
|---|---|---|
| FP1 | bf-070: `#reduce` gives the instruction count at a free a as `fun a => 94`. | **HOLDS** |
| FP2 | bf-070 printed the size list ELIDED (`⋯`). Every printed element is a numeral. | **UNMEASURED** at bf-070 (instrument: the printer); re-driven as FP5 |
| FP3 | bf-070's a = 5 list was elided the same way. | **UNMEASURED** at bf-070; re-driven as FP5 |
| FP4 | bf-070: 1 build, EXIT=0, no timeout. | **HOLDS** |
| FP5 | bf-071 (`pp.deepTerms true`): at a free a and at a = 5 the size lists are 94 numerals each and IDENTICAL, with values {1, 5, 6, 15} (a script parsed the log). `#reduce` of the sum is `fun a => 1274` at a free a and `1274` at a = 5. | **HOLDS** |
| FP6 | bf-071: `bytes_u_all … := by with_unfolding_all rfl` timed out at the bound (FreeAProbe2.lean:22:21; the theorem then carries `sorryAx`). | **FALSIFIED** |
| FP7 | bf-071 was 1 build. | **HOLDS** |
| FR1 | bf-072: `bytes_u_red … := by with_unfolding_all conv_lhs => reduce` timed out at the bound (ConcreteEveryA2.lean:15:33). | **FALSIFIED** |
| FR2 | bf-072: `u32_add_x86_concrete`'s printed statement keeps exactly `ha`, hD, hrip, hs and hev, but its axioms include `sorryAx` (through `bytes_u_red`). | **FALSIFIED** (it does not close) |
| FR3 | Not reached: nothing moved into the library. | **NOT REACHED** |

## What it settles
- **Nothing in the byte count inspects `a`.** The 94 sizes are the same numerals at a free a as at a = 5, and reduction computes
  their sum, 1274, at a free a.
- **The wall is the elaborator's equality check, not the computation.** Six attempts state the byte count as an equation (or
  `Nat.beq`) and close it through the elaborator's definitional-equality check. Each failed at a bound: rfl at the default
  limits, rfl at raised limits, `Nat.beq`, rfl at `.all` transparency, and `conv_lhs => reduce`. Smaller quantities of the same
  code close by `rfl` at a free a: needW 5, the table's needs, and stubHead's 35 bytes. The same quantity closes by `decide` at
  a = 5. My reading is that the check gets lost against a LARGE literal when the term has a free variable. It is a reading, not
  a measurement of Lean's internals.

## What this does NOT claim
- The every-a theorem. It is still open: attempts/ConcreteEveryA.lean (rfl) and ConcreteEveryA2.lean (reduce) keep the proof
  that would close it, given the byte count.
- That no evaluation-based proof exists. Only the five above were tried.

## Next (declared, not taken here)
A method that does not ask the elaborator to equate the whole count with 1274. Two candidates:
- **The structural route.** Rewrite with S3's own `bytes_append`, `bytes_gen` (bytes of `gen` = `gsz`) and `bytes_flatMap`. That
  turns the count into fixed pieces plus `gsz` of main and of the one table body. Then close each piece by `rfl` at a SMALL
  value, as needW closed, and add them with `omega`.
- **Another head.** By the idiom law, after this many same-direction failures a non-author should try it.

## Addendum 1 (2026-12-01, the 114th vir head): evidence's non-author read
evidence read 760e513 and b68fb05 cold from git objects (evidence's non-author read, bus @118,198,498). Its verdict is
**CONCUR**, with one overreach repaired here:
- **"Nothing in the byte count inspects a" holds AT ILEN 15, by definition.**
  - `blen0` gives jcc 6, jmp/call rel 5 and ret 1, and `ilen o` for every other op.
  - `ilen15 = fun _ => 15` ignores its operand, so no size can see an immediate made from a.
  - What the probe adds is that the op SHAPE (94 instructions, which of them are branches) does not depend on a.
  - A `#reduce` shows no residual dependence in a normal form. It does not show that no code path examines a.
  - The measured fact is the kernel theorem `sizes_u` (RESULTS-TARGET-B4), and that is what to cite.
- For row 525 (x86lean's real encoder): its `ilen` reads the operands, so the free-a size list is expected NOT to be constant,
  and the `sizes_u` route will not carry over as is.
