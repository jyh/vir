# RESULTS — STATUS-vir row 770 stage 1: the HARDENED B1's x86 stages 1–3 (pinned fb5ba4d)

Scored by the 182nd vir head on local branch `brownfield-layer`. The order: the generator and the pin (fb5ba4d, BLIND to
elaboration: six mutually importing modules, no probe); the objects (cc13d84) and their one build bf-677; the red, committed
before its build (9e69bee), and bf-678 (its log in the commit with this file).

**B1's hardened chain reaches the source side.** Six files, S2B/{Typed,Statics,Env,Transfer,Src,SrcTyped}Bj.lean, derived from
p1's hardened six (row 745) under B1's delta: the typed lift and its controls, the statics, the env premises, the transfer of
B1's hardened L2 value to the typed instance (`bj_value_typed`, NO domain hypothesis), and `unesc_b1_cvj_srcInRange` (every
configuration of B1's closed instance evaluates in-range atoms, on every store where from's region has length ≤ 2⁶⁰). The one
per-block file gains p2's own block-5 lemma; every other block lemma is p1's, renumbered.

| id | measured | verdict |
|---|---|---|
| X1 | The six committed files are the dry files byte for byte (`cmp` 6 of 6). | **HOLDS** |
| X2 | bf-677, the FIRST build (targets SrcTypedBj, EnvBj): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the six files' own 27 printed theorems within [propext, Classical.choice, Quot.sound] (10 on all three, 17 on [propext]). SrcBj 45 s, the others 1.1–8.2 s. Warnings (not predicted): 11 naming SrcBj, of the template's kinds (unused section variables, `this tactic is never executed` in the default's `first`). | **HOLDS** |
| X3 | 0 occurrences of `NoBug` or `hnb` in the six; `bj_value_typed` passes `unesc_packed_b1_cvj_value` exactly `hsz hk hne hseg hSD hbyte` (generator-asserted, and built). | **HOLDS** |
| X4 | bf-678 (audit; line 113 `goR 5` → `goR 6`, one line): `saltbuild EXIT=1`, **ONE error, at :113:19** (`Application type mismatch`, the second `rfl`), counted in both orders (1 and 0; plain `grep -c error` 1); `y13R`, `y10R`, `y3B` without `sorryAx`; `y5R`, `y3R`, `y1R`, `unesc_b1_cvj_srcInRange` read `sorryAx`. | **HOLDS** |
| X5 | 2 logs (bf-677, bf-678) against the bound 4, at P2. `git diff --name-only --diff-filter=MDR fb5ba4d^..HEAD` from the toplevel lists 0; with `A` added, 11 (the control). | **HOLDS** |

**5 of 5 HOLD.** Blind, and green at the first build: the six files are p1's under token rules, and the one structural change
(block 5 inserted, block 4's successor kept at 5) reused a lemma already proved for the same IR block in p2's chain.

## What it says, and what it does not
- The source side needs no domain for B1 (as for p1: the bug's path advances t and o together); B1 changes only which block 4
  jumps to. The red shows the dispatcher tells block 5 from block 6: the lemma stepped at the wrong tag fails at its `rfl`.
- Not yet x86: stage 2 (row 745's s4, `unesc_b1_x86j_value` through G) and the version composition at x86 remain (row 770's
  next stage).
