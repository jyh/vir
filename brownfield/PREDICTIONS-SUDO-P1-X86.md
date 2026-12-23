# PREDICTIONS — STATUS-vir row 705, stage 4: p1's value through the x86 edge (X86Up), by G

Pinned 2026-12-04 by the 168th vir head on local branch `brownfield-layer`, BEFORE X86Up exists. It is CONDITIONAL on stages 0b–3
going green (none of bf-401, bf-404, bf-405 or bf-407 has finished at this pin). A red there means a dated addendum here before any
stage 4 build. The templates: D6's stage 4 (row 586, RESULTS-SUDO-D6-X86: unesc_x86, green at its first build, bf-279; red bf-280)
and m2's value at x86 (row 607, X86MvV: ONE application of G and ONE rewrite by the value transfer).

## The object
- **`Brownfield/S2B/X86Up.lean`** (`Brownfield.S2BX`, 90 lines), written by **tools/mk_unesc_p1_x86.py** from two scored files:
  - **`up_noFaultPV`**: D6's `uv_noFaultP` proof text with the triple changed to stage 0b's cap-var VALUE triple
    (`UP.unesc_packed_p1_cv_value`) and its hypotheses to the value's (hsz, hk, hne, hseg, hnb, hSD), as m2's `mv_noFaultPV`
    changed `mv_noFaultP`. p1 has NO safety triple (row 704 proved the value, whose first conjunct is the no-fault half); on the
    domain the value triple carries it. D6's `args_of_seg` bridge is not needed (no Args hypothesis).
  - **`unesc_p1_x86_value`**: D6's `unesc_x86` statement under counted renames (eTyU→eTyUp 12, Γu→Γp 11, uvTr→upTr 1, the name 1;
    counted by the tool's regex and by `grep -oF`), with p1's two extra hypotheses (hnb, hSD) and the value `valOf vT` by literal
    blocks. Its proof is X86MvV's: ONE application of `S3.B.G.compile_x86_noovf` (stages 1–3's typing, statics, `envRel_cap2 hfR
    huR`, `loader_ok`, `up_noFaultPV`, `up_srcInRange_typed` with Lf ≤ 2⁶⁰ from `Placed`), then ONE rewrite by stage 2's
    `up_value_typed`.
  - `#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.unesc_p1_x86_value` (row 583's machine check of the statement against G).
- **`attempts/X86UpMutE.lean`** (PX5, one line, :79): G's `envRel_cap2 hfR huR` swapped to `envRel_cap2 huR hfR` (the regions
  against Γ₀'s order [from, user_args]).

## The claim
Every terminating source run of p1's typed instance is matched, at some x86 step count, by an x86 state R3-related to a word run
that ends `done` with words VRel-related at `upTr` to `valOf vT` (user_args itself, `pair (bool true) (int 0)`, two words), or
by a resource exit: on row 704's domain (no argument hits the bug, and the joined output fits D), with D6's x86-layout parameters.

## Predictions
| id | prediction |
|---|---|
| PX1 | `up_noFaultPV` is GREEN on the three axioms with uv_noFaultP's proof text, the triple and its hypotheses changed only. |
| PX2 | **`unesc_p1_x86_value` is PROVED** on the three axioms with **no new S3 or chain lemma**: one application of G and one rewrite by `up_value_typed`. |
| PX3 | `#stmt_id` logs **IDENTICAL, the allowance fired 1 time** (the value `valOf vT` for the run's `valOf w`): the statement IS G's at p1's instance. |
| PX4 | **Budget:** X86Up is 90 lines; ≤ 2 builds to green at P2 on committed sources (≤ 3 counting the red); 0 edits to existing files; 0 hand edits to the generated file. |
| PX5 | **The red** (attempts/X86UpMutE.lean, audit mode): **TWO errors**: "Application type mismatch" at the swapped argument, :79:32, and "unsolved goals" at unesc_p1_x86_value's `by`, :75:96 (columns in characters). 0 errors in up_noFaultPV. **Disclosed:** the two-error rule was measured on an untyped `have` (bf-280; row 585's SX5). Here the same swap sits in an untyped `obtain`, a shape the rule has not been measured on. If it gives ONE error, PX5 is MISSED and that is the finding. |

Builds: `PRIO=P2 ./logged-build.sh bf-408 Brownfield.S2B.X86Up`, then `PRIO=P2 ./logged-build.sh bf-409 attempts/X86UpMutE.lean`,
after bf-407 reads green.

## Not in this stage
Item 5 at x86 (p1's and p2's compiled runs both return `valOf vT` on the domain) is the next pin: p2's half is `unesc_x86` under
`hSD` (vOfP's `if_pos`).

## What would show this file wrong
- a premise of G that p1 cannot supply from stages 1–3 and the value triple;
- a new S3 or chain lemma, or any axiom beyond the three;
- `#stmt_id` reading anything but IDENTICAL with one allowance;
- a hand edit to X86Up.lean, or this file edited after X86Up exists (an addendum for an earlier stage's red is allowed, dated).
