# RESULTS-CARES-WHOLE-S3C-2B — STATUS-vir row 792 S3c-2b: blocks 15–18, the "." name and q + 12, proved and scored

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S3C-2B, pinned at
7a644ad before any build of its objects. ADDENDUM 1 (6ce91ac) re-pinned the red file's moved lines after the green and before
the red build.

## Verdict: 3 HOLD (WS3C2B-3 through its ADDENDUM 1 restatement), 2 FALSE; `dotW` is proved
`dotW` steps blocks 15–18 of c-ares ares_create_query's hardened term, W5's "." special case followed by `q += HFIXEDSZ`. It
starts at b15 with name.addr = 0 and q = 0 and continues to b19, the label loop's entry, which `o19W` (S2) takes:
- name.addr = 1 exactly when the name is "." (byte 0 is 46 and byte 1 is 0), else 0;
- q = 12;
- the heap passes through unchanged.

| id | verdict | the measurement |
|---|---|---|
| WS3C2B-1 | **HOLDS** | At the pin, and again at HEAD, all twelve files of the six modes regenerate `cmp` 0. |
| WS3C2B-2 | **FALSE** as pinned | bf-740 was red with 1 error: the poison join's simp takes `name + (0 + 0)` to `name`, a form no byte fact named. bf-742 was red with 4 errors: `simpa` would not identify `Width.w8.n` with `8`. bf-743 is green: `saltbuild EXIT=0`, 0 errors, 0 `sorry`. `dotW` prints [propext, Classical.choice, Quot.sound]; `not_dec_true'` depends on no axioms. |
| WS3C2B-3' | **HOLDS** | bf-744: `saltbuild EXIT=1`, exactly 2 errors in both orders: `dotW_m2` at :47 (the "." leaf's `exact`) and `dotW_nobyte` at :70 (its first `ite_cases`: the stepper stopped at the poison join). No error on any other line. |
| WS3C2B-4 | **FALSE** | 4 object logs (bf-740, bf-742, bf-743, bf-744), not 2. That is within the priced 2–5. bf-741 was never run. |
| WS3C2B-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 7a644ad^..6ce91ac` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |

## A slip, disclosed
The `Width.n` fix was applied by a `sed` over the generator. Its pattern also matched two identical lines in the S3c-1 strlen
template, which would have changed S3c-1's proved output. The two lines were reverted before any build, and every mode
regenerates `cmp` 0. A pattern edit to a shared generator is checked by regenerating every mode, not only the one it targets.

## What remains of S3c-2, then S4
- b0 (the two out-cells and the entry state), b5 (ENOMEM: retval 15, to b55), b46 (the root 0, type and class: 10 stores) and
  b51 (the OPT record: 8 stores). b46 and b51 carry stage 3's heartbeat flags.
- Then S4, against `CWS.query`.
