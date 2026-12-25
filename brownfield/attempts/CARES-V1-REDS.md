# Row 709 step 4 CV1 (PREDICTIONS-CARES-VALUE-1 CW5): the two reds, pinned to their lines AFTER the green (bf-367) and BEFORE any run

Each mutant is Brownfield/GreenCaresV1.lean at the green (bf-367) with ONE line changed (`diff` shows one line), written by a script
that finds the line from its declaration's header (the session's mk_cv1_reds.py), built as an audit (`PRIO=P2 ./logged-build.sh
bf-NNN attempts/CaresV1MutX.lean`). The author's expectation, written before the run:

| red | the line | expected |
|---|---|---|
| A | c8V :140, the zero branch's `· exact absurd hz (hnz p hp h)` → `· omega` (CW5 (a): NoZ unused where the count loop meets a zero) | **ONE error, at :140** (`omega could not prove the goal`: p = z from p < z alone is false; only NoZ refutes p < z). |
| B | c19V :182, block 25's IH call with `W` in place of `W ++ [byt name fn p']` (CW5 (b): W not extended by the stored byte) | **THREE errors: two at :183** (the length side `(by simp; omega)`, now `|W| = t + 1` against hW: `|W| = t`; and `hWf'`, now a type mismatch, `W ++ [byt p'] ++ …` against `W ++ …`) **and one at :184** (put_snoc's pattern `put q0 (W ++ [byt p']) fq` is not in H, so the rewrite fails; H25's tactic block stops there). |

**0 errors in any other declaration**, in each. **Axiom lines:** A, c8V names `sorryAx` and c19V does not; B, c19V names
`sorryAx` and c8V does not.
