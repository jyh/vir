# RESULTS — STATUS-vir row 586, stage 4: D6 through the x86 edge (PREDICTIONS-SUDO-D6-X86, pinned fa89c54)

Scored by the 131st vir head on local branch `brownfield-layer`. The order:
1. the pin (fa89c54), conditional on stages 0b–3;
2. InstUv, X86Uv and the red X86UvMutE committed before any build (1ee45ab);
3. bf-279 and bf-280. A waiter fired them only after bf-278 (stage 3) read `saltbuild EXIT=0`.

**`Brownfield.S2BX.unesc_x86` is PROVED at the first build** (bf-279: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
InstUv 1.0 s, X86Uv 1.1 s), on `[propext, Classical.choice, Quot.sound]`.
- sudo 1.9.5p2's FIXED `unescape` loop (CVE-2021-3156's fixed function, D6: k ≠ 0 arguments packed back to back in one from
  region) is compiled by VIR's S1, S2 and S3 over the THIN B chain. Every terminating source run of its typed instance is matched,
  at some x86 step count, in one of two ways:
  - by an x86 state R3-related to a `.done ws` word state with `VRel … (prod tbool tint) (valOf (vOfP (joinS fr ff 0 zs) D)) ws`.
    That value is user_args itself (`pair (bool true) (int 0)`) when the joined output fits D = size's size_t reading, else NULL,
    as TWO words;
  - or by S3's resource exit.
- Its hypotheses are the value's (size's reading fits user_args, k's reading is the number of arguments, k ≠ 0 arguments, Seg),
  `inRange` of size and k, the frame, the loader facts (`Placed`, `CellsInR`, the two region lookups), and the x86-layout parameters
  as in compile_x86_proved.
- It is the THIRD program through the x86 edge, after crc32_z and strlcpy, and the first with a POINTER result.

## Scored
| id | measured | verdict |
|---|---|---|
| UX1 | `unesc_cv_compiled` is green on the three axioms: one application each of `uv_compile_noovf`, `uv_srcInRange_typed` (Lf ≤ 2⁶⁰ from `Placed`) and `uv_value_typed`. | **HOLDS** |
| UX2 | `args_of_seg` is green on **[propext]** by its two equations. `uv_noFaultP` is green on the three axioms, as sv_noFaultP's text after names (with `k'` for its two inner binders, so that D6's `k` is not shadowed). | **HOLDS** |
| UX3 | `unesc_x86` is PROVED on the three axioms with **no new S3 or chain lemma**: s2_init, S3.B.lift3u and S3.B.word_no_fault, as strlcpy_x86. **No pair-specific premise appears**: the result is two words through `VRel.pair`, and nothing in stage 4 mentions it beyond `uvTr`. | **HOLDS** |
| UX4 | **Lines:** InstUv 39 ≤ 50, X86Uv 102 ≤ 110. **1 build to green** (≤ 2), `ticket P2`, on committed sources; 2 counting the red (≤ 3). 0 edits to existing files. | **HOLDS** |
| UX5 | bf-280 (attempts/X86UvMutE.lean, one line, :84: `envRel_cap2 huR hfR` in h0) gave `saltbuild EXIT=1` with **TWO errors**: :84:42 "Application type mismatch", the pinned argument; and :75:96 "unsolved goals" at unesc_x86's `:= by`. There are 0 errors in InstUv and uv_noFaultP. The audit's axiom line shows `sorryAx` in unesc_x86 only, so the receipt line moves with the red. | **HOLDS** (row 585's SX5 count, applied at the pin) |

## Row 586, all stages
| stage | pin → results | builds |
|---|---|---|
| 0a | b1a676d → RESULTS-SUDO-D6-CV0 | bf-271 |
| 0b | 595f503 → RESULTS-SUDO-D6-CV | bf-272 (green), bf-273, bf-274 (reds) |
| 1 | 1544375 → RESULTS-SUDO-D6-TYPED | bf-275 |
| 2 | baa780f → RESULTS-SUDO-D6-STATICS | bf-276 (green), bf-277 (red) |
| 3 | 07368bd → RESULTS-SUDO-D6-SRC | bf-278 |
| 4 | fa89c54 → this file | bf-279 (green), bf-280 (red) |
Every stage was green at its first build: 6 green builds and 4 pinned reds, each red at its pinned site and count. Row 585 took
15 runs.

## Limits
- Partial correctness and the resource escape are compile_x86_proved's own. The x86 layout hypotheses stay parameters.
- TypingB's ownership is vacuous through T's state tuple (RESULTS-SUDO-D6-TYPED TU5).
- The claim is about D6, the FIXED loop over packed arguments (row 548's re-scope). It is not about sudo's whole `set_cmnd`.
- Nothing is pushed: jyh/vir is public, and the brownfield branch waits on the 12-04 page (row 523's hold).

## Addendum (2026-12-02, the 132nd vir head): UX3 scored by machine
unesc_x86's statement identity, read by eye here, is now checked by `#stmt_id` (row 583 step 2, RESULTS-STMT-ID). Brownfield/S2B/StmtIdChecks.lean:17 logs `IDENTICAL (the allowance fired 1 time(s))` against G (`S3.B.G.compile_x86_noovf`) at bf-300 and bf-302. The comparison is on elaborated `Expr`s, syntactic after unification, with ONE allowance: VRel's value argument, the program's value for G's bound `w`. No verdict here moves.
