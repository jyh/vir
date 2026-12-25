# PREDICTIONS — STATUS-vir row 779: the bottom edge as a TEST ORACLE, the sudo arm

Pinned 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`, BEFORE tools/sudo_oracle_x86.py has run a build. No
Lean. PRICE-ORACLE-X86's arm O1 for sudo's unescape_packed: p1 (SUDO_1_9_5p1), p2 (SUDO_1_9_5p2, the shipped fix) and B1 (the
agent-written fix), clang's x86-64 code under Rosetta against what the hardened x86 theorems PROVE our compiled code returns.

## What is proved, and what is only a spec comparison
At x86 the theorems prove the RETURN: p2's `unesc_x86j` returns `vOfP (joinS …) size` (UA when |S| <= D, else NULL) on every
case; p1's `unesc_p1_x86j_value` returns `vT` (UA) in item 5's domain (no argument hits the bug, and |S| <= D); B1's
`unesc_b1_x86j_value` returns `vT` whenever |S| <= D (no NoBug premise). The user_args BYTES are compared to `spec`
(tools/sudo_d6_native.py, row 552's spec read from the Lean definitions): a spec comparison beyond the x86 conclusions.

## Measured before the pin (the populations only, no build: a scratch script loading the pinned tool)
| population | cases | p1's domain | |S| <= D (p2's, B1's domain: p2 every case) | control: p1's model vs p2's proved tag |
|---|---|---|---|---|
| A (sudo_d6_native's, sizes 0, |S|-1, |S|, |S|+1) | 40,403 | 16,382 | 20,202 (20,201 with |S| > D) | 24,021 |
| B (A's distinct inputs, tail [97, 0], sizes |S| and |S|+4) | 20,202 | 16,382 | 20,202 | 2,019 |
- The arm64 model (sudo_item5.model) meets every proved tag and every spec byte in each version's domain, on both populations;
  p1's model faults on all 20,201 cases of A with |S| > D.
- The arm64 B1 run (logs/cand763-sudo-fix.out, population A): "native FAULT 20201 of 40403", and B1 equals p2 on the other 20,202
  ("BUG/EQ 3820" + "IN/EQ 16382").

## The object
tools/sudo_oracle_x86.py (committed with this pin): sudo_item5.py loaded by path and reused verbatim (populations, DRIVER, native,
model, agree, in_domain), with sudo_d6_native's spec through it. Six builds (p1, p2, B1 × A: ASan -O0 -g, B: ASan -O2 -g), each
`-arch x86_64`. ONE run, its output in logs/oracle-sudo-x86.out.

## Predictions (each at BOTH builds)
| id | prediction |
|---|---|
| OS1 | All six builds rc 0; `file` reports x86_64 for each. |
| OS2 | The return tag equals the PROVED tag on every in-domain case: p1 **16382 of 16382** (A and B); p2 **40403 of 40403** (A), **20202 of 20202** (B); B1 **20202 of 20202** (A and B). |
| OS3 | The user_args bytes equal `spec` on the same cases, the same counts. |
| OS4 | p1 and p2 against the arm64-scored model (exact: outcome, fault kind, region and offset): **0 disagreements** on every case (40,403 in A, 20,202 in B). (Named risk at B, as for c-ares: an -O2 access widened across a block's end would move ASan's first-fault offset.) |
| OS5 | B1 off its domain: A **20201 cases, every one a FAULT** (the arm64 figure); B 0 cases. |
| OS6 | The control: p1's x86 outcomes scored against p2's proved tag differ on **exactly 24,021** (A) and **2,019** (B) cases. |
| OS7 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; no file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..<the result's commit>` lists 0; with `A`, the control). |

## What would show this file wrong
any OS line other than predicted; this file edited after the run, except a dated addendum.
