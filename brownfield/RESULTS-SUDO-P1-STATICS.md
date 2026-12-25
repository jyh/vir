# RESULTS — STATUS-vir row 705, stage 2: p1's statics, env and value transfer (PREDICTIONS-SUDO-P1-STATICS, pinned f455305)

Scored by the 168th vir head on local branch `brownfield-layer`. The order:
1. the pin, with tools/mk_unesc_p1_s2.py, conditional on stages 0b and 1 (f455305);
2. StaticsUp, EnvUp, TransferUp and the red StaticsUpMutL, written once by the tool, committed before any build (ac33bc3);
3. bf-405 (green), then bf-406 (the red).

The condition was met before bf-405 ran: its chain started it only after bf-401 (stage 0b) and bf-404 (stage 1) both read
`saltbuild EXIT=0` (chain log: 12:37:09).

**GREEN at the first build** (bf-405: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; StaticsUp 4.3 s, EnvUp 1.1 s,
TransferUp 7.0 s).
- `Brownfield.S2BE.up_compile_noovf` (p1's S2B instance compiled by S1∘S2 against the scaled loader, its result VRel-related at
  `prod tbool tint`) and `Brownfield.S2BS.up_value_typed` (p1's value off the bug carried onto the typed instance) are on
  `[propext, Classical.choice, Quot.sound]`.
- Every static lemma is on [propext].

## Scored
| id | measured | verdict |
|---|---|---|
| PS1 | `up_ok2` is green by the two-bind `show`; `ctlUp_ok2_big` (size = 2⁶³) is `false` by `rfl`. Both on [propext]. | **HOLDS** |
| PS2 | `up_hT`, `up_good`, `up_hlen` and `up_link` are green on [propext]; `up_link` holds by `rfl` with Γ₀'s order [cap fr, cap ua]. | **HOLDS** |
| PS3 | `up_value_typed` is green on the three axioms, from `UP.unesc_packed_p1_cv_value`, with TransferUv's proof text after names and p1's statement (hnb, hSD, the fixed post). No ⟶₂ lemma is new. | **HOLDS** |
| PS4 | `up_compile_noovf` is green on the three axioms: `envRel_cap2` unchanged, `loader_ok`, `hsrc` open. No premise specific to p1. | **HOLDS** |
| PS5 | bf-406 (attempts/StaticsUpMutL.lean, line 54) gave `saltbuild EXIT=1` with **TWO errors, both on `up_link`**: **:52:0** "Not a definitional equality" (the docstring's line, the rule PREDICTIONS-SUDO-P1-CV Addendum 1 re-derived) and **:54:108** "Type mismatch". 0 errors elsewhere. | **HOLDS** |
| PS6 | **Builds:** 2 ≤ 3 (one green, one red), `ticket P2`, on committed sources. **0 edits to existing files**: the non-record files changed since 17bc9e7 are tools/cv_port.py only (stage 0b's declared key). **0 hand edits**: each output has one commit (ac33bc3). | **HOLDS** |

## Reading
- D6's three stage 2 files type a second sudo loop with names only, and TransferUv's proof text takes p1's fixed post as m2's
  TransferMvV took m2's: the transfer is generic in the post.
