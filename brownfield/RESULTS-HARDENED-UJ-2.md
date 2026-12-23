# RESULTS — STATUS-vir row 745, D6's stage 3: the HARDENED loop evaluates in range (pinned f69daa3)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (f69daa3); the
objects, committed before any build (ae17e2a); bf-584 (RED at the named risk); bf-585 (a measurement); ADDENDUM 1, the repair and
both logs (5e0c967); bf-586 (green); ADDENDUM 2 and the red (57558b8); bf-587 (the red).

**The hardened D6 term evaluates in range at every configuration of its run, from the plain claim's one hypothesis (from's
region length ≤ 2⁶⁰); no cell value is needed.** `SRCUJ.unesc_cvj_srcInRange` and `S2BS.uj_srcInRange_typed` are the plain
claims renamed. **One declaration carries a DISCLOSED budget:** `y12R` (block 12, which holds a poison statement in EACH arm of
its `o + 1 = 0` test) measured 214,199 heartbeats against the default 200000 and is built under `set_option maxHeartbeats 400000
in`, written by the generator and named in the file beside it.

| id | measured | verdict |
|---|---|---|
| HU14 | SrcUj and SrcTypedUj byte-equal to the dry run at ae17e2a (`cmp` 0 each). The repaired SrcUj (5e0c967) is the generator's output after ADDENDUM 1's one edit: two added lines against ae17e2a (`diff`). | **HOLDS** |
| HU15 | bf-584, the first build: `saltbuild EXIT=1`, `y12R` over 200000 heartbeats (and `y10R`, which applies it). **Not green at the first build.** The pin's second sentence, that any error would be a heartbeat limit in a declaration whose block gained a statement, held. After the disclosed repair, bf-586: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; both claims the plain ones renamed; every printed axiom set within the three. | **FALSE as worded** (its named risk fired; repaired with a disclosed budget) |
| HU16 | bf-587 (audit, `hLf` weakened to 2⁶³ in the claim's statement only): `saltbuild EXIT=1`, **ONE error, at :263:32**, as ADDENDUM 2 placed it. | **HOLDS** |
| HU17 | 4 logs (bf-584 red, bf-585 measurement, bf-586 green, bf-587 red) against the bound 3. `git diff --name-only --diff-filter=MDR f69daa3^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **FALSE** (one log over: the measurement) |

**2 of 4 HOLD; HU15 and HU17 false, each by the risk the pin named.**

## What it says, and what it does not
- The price's per-binding model (row 588: ~4.1k heartbeats per binding stepped in range) does not see an `ite` whose two arms each
  gained a statement; block 12 is the D6 block of that shape, and p1's block 9 and m2's block 8 are the same shape (UJ-0's
  census). Their stage 3 should carry the same measured budget from the first draft, or a split; the next pins say which.
- The budget is a measurement, not a split (a seat card, which says split). Arm (B), the split, was not taken:
  ADDENDUM 1 records both arms.
- Stage 4a (InstUj, X86Uj) is not done. 8 logs so far against D6's 5–11.
