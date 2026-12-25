# STATUS-vir row 704, step 2: the fix packet's item 5 for sudo CVE-2021-3156 (D6), as a THEOREM: RESULTS

Written 2026-12-04 by the 163rd vir head on local branch `brownfield-layer`, against PREDICTIONS-SUDO-ITEM5-LEAN. The order:
- the pin, with the draft unbuilt (e1fe5e7);
- bf-350, green at the first build: queued 02:29, built by 03:30, the module in 6.2 s;
- the two reds generated from the green file and committed before their builds (de47e03);
- bf-351 and bf-352 (this commit). **The draft was never edited:** `Brownfield/GreenUnescD6P1V.lean` is byte-for-byte the pinned file.

## The result
**`Brownfield.SP1.unesc_item5` is PROVED** (bf-350, `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, on propext,
Classical.choice and Quot.sound). It is the fix packet's item 5 for a real CVE and the fix its maintainers shipped. On every input
that never hits the bug, sudo 1.9.5p1's vulnerable unescape loop (p1) and 1.9.5p2's (p2) satisfy the SAME value triple from the
same precondition, over T's unmodified terms of both: no run of either faults, and every run of either that finishes returns
user_args, leaves from unchanged, and leaves user_args holding S with its last byte overwritten by NUL.
- "Never hits the bug" is the domain that row 704's census DEFINED and measured on two axes (RESULTS-SUDO-ITEM5). No argument
  `hitsBug` (unesc's recursion plus one clause), and |S| ≤ D.
- Without the first clause the statement is FALSE (`p1_value_needs_domain`, by DI4's V2).
- Its half for p1 is `unesc_packed_p1_value`: the vulnerable loop's VALUE on the domain. It is the first theorem here about the
  code BEFORE a real fix that states what that code computes.

## Scores
| id | measured | verdict |
|---|---|---|
| IL1 | `unesc_packed_p1_value` closes on DV2's four hypotheses plus `hnb` and `hSD`, with the three axioms (bf-350, :371). | **HOLDS** |
| IL2 | d3V carries DV1's invariant plus `hitsBug (bsR fr ff z o) = false`. The bug clause has exactly one use, at :204 (`o + 1 < z` at a backslash), and R1 confirms it: one error, there. t < D comes through `unesc_len_pos`. | **HOLDS** |
| IL3 | d1V is green. Block 12 is reached by `goRP` (the chain's default; `example … length = 12 := rfl` checked). | **HOLDS** |
| IL4 | `unesc_item5` is IL1 + `unesc_packed_value` + `simp only [vOfP, hOfP, if_pos hSD]`, with no other lemma (:372). | **HOLDS** |
| IL5 | `p1_value_needs_domain`: four `by decide`, `segV2` and `p1_refuted_V2`, including the `decide` over joinS (\|S\| = 4 ≤ 4) (:373). | **HOLDS** |
| IL6 | **R1** (bf-351, attempts/Item5RedDomain.lean, line 76 `[b] => false`): `saltbuild EXIT=1`, **1 error, at 204:33** (`decide` proved the bug clause's negation false). **R2** (bf-352, attempts/Item5RedSpec.lean, line 331, the post without the NUL): `saltbuild EXIT=1`, **2 errors, at 334:11 and 347:10** (application type mismatch: d0V's value, and unesc_item5 applying the mutated statement). Counted in both orders. Each red is its one-line `diff` against the green file. | **HOLDS** |
| IL7 | **Green at the FIRST build.** No risk site was hit. Two linter warnings at :118 and :124 (d12V's `convert … <;>`, DV2's form). | **HOLDS** |
| IL8 | **3 builds** (bf-350..352), each `ticket P2` through `logged-build.sh` on committed sources. `git diff --stat e1fe5e7` over GreenUnesc*, Stepper*, TL_*, RefuteUnesc* and SudoWit* is EMPTY, the new file included. | **HOLDS** |

**Step 2 whole: 8 of 8 HOLD**, with one file of 373 lines and 3 builds. Row 704 whole: 15 predictions, 15 HOLD.

## The packet for this CVE, as it now stands (the 11-28 brief's five items)
1. The source diff is upstream's (object-SUDO's two blobs). In D6 it is `from[1] != '\0'` plus two room checks.
2. The violated invariant, one sentence: *a lone trailing backslash makes the loop escape the argument's NUL, so it reads on into
   the next argument (or past the region) and writes more than the caller sized.*
3. The witness is PROVED (`p1_refuted_V1`, `p1_refuted_V2`, row 548) and CHECKED natively (DN3).
4. The patched code is safe and its value is PROVED: DV2, and through the x86 edge for D6 (row 586).
5. **"The patch changes nothing for inputs that never hit the bug" is PROVED (this file), and MEASURED on two axes (step 1). It
   is FALSE without the domain's bug clause:** the fix also changes 1,801 values that p1 returned without faulting (step 1, B).

## Limits
- Partial correctness: a Triple says no run faults and every FINISHING run meets the post.
- T is trusted. The theorem is about `TL_unesc_packed_mc` and `TL_unesc_packed_fixed_mc` as printed. Step 1's native axis is the
  check that does not pass through T.
- This is the D6 form (arguments packed in one region; SURVEY-SUDO), not sudo's real caller. The fix was CARRIED here, not found
  by an agent: the maintainers wrote it.
- L2 only. Item 5 at the x86 we proved is row 705.
- A non-author read is OWED.

**What would show this file wrong:** a verdict not read from bf-350..352's `saltbuild EXIT=` lines and their errors, or a red that
is not its one-line `diff` against the green file at e1fe5e7.
