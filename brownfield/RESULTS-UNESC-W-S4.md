# RESULTS-UNESC-W-S4 — STATUS-vir row 823 S4: THE VALUE of the W twin from its closed program (scored against PREDICTIONS-UNESC-W-S4 and its ADDENDUM 1)

Scored 2026-12-06 by the 197th vir head on local branch `brownfield-layer`; the pin is 10416d6c, ADDENDUM 1 is 4a6868f3 (before
bf-902). **Every result names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS (0 NULL,
j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## Scores
| id | verdict | the reading |
|---|---|---|
| US4-1 | **HOLDS** | A fresh regeneration by the addendum's tools/mk_unesc_w_s4.py into scratch: `cmp` 0 for both files. |
| US4-2 | **FALSE as pinned** | bf-901: `saltbuild EXIT=1`, 1 error (A 0, B 1) at 105:91, omega with w0V's `La` an unassigned metavariable (ADDENDUM 1). |
| US4-2′ | **HOLDS** | bf-902: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the 8 axiom lines within the three: `eWv'_eq` and `w_heap` [propext]; `joinW_len`, `cellsAt_bytes`, `cellsAt_noZr` [propext, Quot.sound]; `tagsAt_of_tagsW`, `unesc_w_cvj_value`, `w_witness` [propext, Classical.choice, Quot.sound]. Built in 2.6 s. |
| US4-3 / -3′ | **HOLDS** | bf-903 (`GreenUnescWJV3Red`): `saltbuild EXIT=1`, exactly 2 errors (A 0, B 2): 40:18 (`unesc_w_value_noNul`'s `exact jWv H rfl rfl`, `Application type mismatch`) and 43:2 (`w_heap_bad`'s `decide`, which proved the proposition false). |
| US4-4 | **FALSE as pinned** (the log count) | 3 logs (bf-901, bf-902, bf-903), not 2, as ADDENDUM 1 said. The file clause holds: `git diff --name-only --diff-filter=MDR 10416d6c^..HEAD` lists 0 files. |

## What is now proved (Lean, over T's unmodified hardened W term, from its CLOSED program)
**`unesc_w_cvj_value`:** for sudo 1.9.5p2's set_cmnd W twin (the fix of CVE-2021-3156), with
- NewArgv holding the tags ts ≠ [] (S1b's `TagsW`: cells 1..m the tags, each 1 or 2, cell m + 1 zero, |ts| + 2 ≤ La);
- each string s_j bytes, its least zero z_j inside its region, z_j < 2^63;
- the asked size `sizeW` = Σ (z_j + 1) under 2^64 and EQUAL to call's length (heapcap's allocator contract);

the run of `eWv'` (the cap-var term with its four caps substituted) from the four regions returns `(true, 0)` (user_args, not
NULL) and leaves call holding `(joinW …).dropLast ++ [0]`: each argument unescaped (a backslash before a non-space dropped),
the arguments joined by single spaces, NUL-ended. NewArgv, s1 and s2 are unchanged.
- `eWv'_eq`: the 68 KB closed instance folds to block 0's state by `rfl` (the right-hand side spliced from
  tools/splice_entry_cv.py).
- `joinW_len`: the output never exceeds the asked size, so neither room check takes its NULL arm.
- **The closed witness `w_witness`:** the claim at object-SUDO/w.native.txt's row `p2 5c,00 78,79,7a,00 0,1,2,0 -> STR
  5c,20,78,79,7a,00` (s1 is the CVE's trailing backslash, run under the fix): every hypothesis discharged by `decide`, and the
  heap restated as the NATIVE output bytes (`w_heap`: the spec's heap there IS the native binary's).
- **The reds:** the heap claimed without its NUL fails at the jump; one native byte changed fails its `decide`.

## Its limits, stated with it
- **The tag deviation** (above): T's term reads NewArgv's cells as tags naming s1 and s2, not addresses.
- **Two strings:** T's `--in-tag 2` names two string regions; arguments are drawn from s1 and s2 (any number of arguments, any
  order, repeats allowed), not from m distinct strings.
- **The allocator is trusted:** heapcap's `ite false` at block 8 is malloc's contract (never NULL; call is the region, of the
  size asked). The claim assumes call's length IS sizeW.
- **ts = [] is outside the claim** (the size test returns NULL there; not proved here).
- **The witness** shows the hypotheses jointly satisfiable at a natively measured instance; it does not run the triple on a
  concrete store (the four-region precondition's satisfiability is RefuteUnescW's `P4` at `wst4`).
- **L2 only:** the x86 stages (PRICE-SUDO-SETCMND-B §4 step 4) are not begun.

## Row 823's cost (PRICE-UNESC-W-0B's estimate 12–31 logs for 0b + R)
S1 4 · S2 2 · S3a 3 · S3b 5 · S4 3 = 17 logs for 0b's Lean, plus R (row 822) 2: **19**, inside the estimate. Three of the
seven pinned stages (S3a, S3b-2, S4) had a pinned prediction FALSE, each fixed by a one-line or one-lemma change recorded in an
addendum before the fix; S1, S1b, S2 and S3b-1 held as pinned.

## Disclosed
- bf-901's and bf-903's logs each carried one home path in the LEAN_PATH trace; rewritten to the committed form before the add.
