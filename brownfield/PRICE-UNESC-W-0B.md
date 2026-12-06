# PRICE-UNESC-W-0B — stage 0b for sudo `set_cmnd`'s W twins: the value triple of the hardened fixed term, and the refutation of the unfixed one (STATUS-vir row 820)

Written 2026-12-06 by the 195th vir head on local branch `brownfield-layer`, after stage 0a (RESULTS-UNESC-W-0A: both hardened
terms pass the compiler's source-side checks at the first build). **No Lean; nothing here is a prediction.** §1 is measured; every
log figure is an ESTIMATE. **Every result this prices names the helm's condition (@130,049,419): under `--in-tag` the caller's
pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte
sudo's caller.**

## 1. Measured: where the existing proofs land (a scratch probe over T's labels, the hardened intake)
- **The D6 packed term (TL_unesc_packed_fixed_mcvj, 19 blocks) maps onto the W fixed twin (29 blocks) at a label offset of +10:**
  D6 b1–b18 (`for.cond` … `return`) are W b11–b28, the same labels in the same order once trailing digits are stripped (18 of 19;
  D6's `entry` has no W counterpart at b10).
- **New code, 11 blocks:** W b0–b10: the entry, D7's sizing walk (`for.cond`, `for.body`, `while.cond`, `while.body`,
  `while.end`, `for.inc`: the outer walk over the TAG array and the inner strlen loop through the dispatch), `for.end`, the
  malloc and its NULL test (`lor.lhs.false`, `if.then`), and `if.end` (the copy loop's set-up, `av = NewArgv + 1`).
- **Where the mapped blocks must differ (read from T's rules, not yet token-diffed):**
  - every read through `from` (W b13 `*from`, b14 `from[0]`, b15 and b16 `from[1]`, b22 `*from++`) is T's K-way dispatch on
    the tag in W, a direct load in D6;
  - b11 `for.cond`: D6 tests `k != 0`; W loads `*av`, stores the tag in `from`'s slot and tests it against 0;
  - b26 `for.inc`: D6 steps `k--, from++`; W steps `av++` (from restarts in the next string's region);
  - the layouts: D6 carries `k`, `size.addr`, `k.addr`, `from.addr`, the region `user_args`; W carries `d7`, `av`, `NewArgv`,
    `call`, `s1`, `s2` and from's TAG (last). So a port is by a slot map plus a dispatch lemma, never a token-for-token copy.
- **The templates:** GreenUnescD6CvJ (241 lines: the hardened state and safety), GreenUnescD6CvJV1/V2 (172 + 176 lines: the
  value, ending in `unesc_packed_cvj_value`), RefuteUnescD6 (123 lines: the unfixed refutation at an instance, D6's W2 shape).

## 2. The steps, in order (ESTIMATES in logs)
| step | what | logs |
|---|---|---|
| S2a | **no Lean:** the token diff of D6 b1–b18 against W b11–b28 under a slot map derived from both layouts, with the dispatch normalised to a load (`ite (t = j) (load s_j o)` → `load from o`): measures how much of the loop is D6's up to the map and the dispatch, as cares_whole_s2a did for c-ares | 0 |
| S1 | the W state `sW` (slots read from T's layout), the spec (what C computes: the unescaped arguments joined by spaces, NUL-ended; on the tags, `spec_W(args) = spec_D6(pack(args))` is the bridge to D6's spec), the pre-condition (NewArgv's cells are the tags [0, t1 … tm, 0], tj in 1..2, each s_j NUL-terminated, CAP_call exactly the size asked) and the post-condition | 2–4 |
| S2 | the copy loop by a port of D6's value proof: the slot map, plus ONE generic lemma, "the dispatch under tag = j reads s_j" (vrunV decides the ite from the state fact), used at the five reads | 4–10 |
| S3 | the 11 new blocks: D7's sizing walk (a strlen loop per argument, through the same dispatch lemma, and an outer walk over the tags), the malloc, the set-up | 4–10 |
| S4 | the claim: assembled into the value theorem against the spec, with the return `pair (bool true) 0` and the heap bytes | 1–4 |
| R | the unfixed release (1.9.5p1): its refutation at the CVE's instance (an argument ending in a backslash: the read past s1's NUL that RESULTS-SUDO-W-DIFF measured, a closed run in RefuteUnescD6's form) | 1–3 |
| **0b + R** | | **12–31** |

The x86 stages follow (PRICE-SUDO-SETCMND-B §4 step 4: 8–15 logs). The original 25–50 for the whole route stands as an estimate.

## 3. The recommendation
**S2a first (no Lean; it can reprice S2), then R (cheap, and it is the CVE's refutation in Lean), then S1, S2, S3, S4.**
- R before the value proof: a closed-instance run needs no spec and no invariant, and it is the half of the result that the
  differential already measured natively.
- Each step gets its own predictions file before its first build (the row 722 form).

## What would show this price wrong
- S2a finding mapped blocks that differ beyond the map and the dispatch (then the port is per-block, and S2 moves to its top).
- The dispatch lemma not closing by `vrunV` deciding the ite (a tag known only as `t = j` in a hypothesis, not in the state's
  normal form: then each read needs a case split on t, as bf-798's stage-3 const tests did).
- D6's tactic text naming tuple positions that move under the map (c-ares 0B's second risk, unmeasured here).

## ADDENDUM 1 (the same head, row 821): S2a DONE — 16 of 18 mapped blocks EQUAL
`tools/unesc_w_s2a.py` (logs/unesc-w-s2a.out; its `--selftest` T1–T6 PASS, logs/unesc-w-s2a-selftest.out) compares D6 b1–b18 with
the W fixed twin's b11–b28, arm by arm, in cares_whole_s2a's form, under:
- a map by (kind, slot) derived from both layouts: size.addr → size, from.addr → from (both moving), user_args → the heap cap
  `call`, D6's `from` region → `s1`, to, retval (offset and flag) to themselves. D6's `size` and `k` parameters and `k.addr`
  have no W counterpart; W's `d7`, `av`, `NewArgv`, `s2` and from's TAG are FRAME, passed through unchanged by every EQUAL block;
- the tag DISPATCH rewritten to D6's capvar load, only in its exact shape (every branch j tests t = j and reads at the same
  offset; the last else reads at −1). T6 refuses a dispatch whose second branch reads elsewhere; T5 reads a planted o + 1 inside
  a dispatch as a DIFF; T4: the rewrite is the identity on D6's term; T3: b3/b13 is EQUAL with the rewrite and DIFF without it.

**16 of 18 are EQUAL up to the map and the dispatch: the whole inner loop, its room checks, both exits, `for.end` and `return`.**
The 2 DIFFs are the two named differences, nothing else: b1/b11 `for.cond` (D6 tests `k != 0`; W loads the tag from `*av`, sets
from's tag and offset 0, and tests the tag) and b16/b26 `for.inc` (D6 steps `k--, from++`; W steps `av++`).

**For S2:** the port is D6's value proof under this map plus ONE lemma (a read through the dispatch under tag = j is a read of
s_j); the two DIFF blocks are written by hand with the 11 new ones (S3). S2 stays at 4–10 logs, now with evidence for its low
end. The third risk stands, unmeasured: D6's tactic text naming tuple positions (W's state has 12 components, D6's 10).
**Red backwards (scratch, not of record):** the per-branch offset check removed, T6 fails, alone; the per-occurrence binder naming
reverted, the main run reads b12/b22 as DIFF again (a FAIL-SAFE survivor of the selftest: it can only add a difference).
