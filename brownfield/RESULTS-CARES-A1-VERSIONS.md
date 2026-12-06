# RESULTS — STATUS-vir row 762 stage 4: the AGENT-WRITTEN fix A1's version theorem (pinned ff22311)

Scored by the 181st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_versions_a1.py (ff22311);
the object, the red and both logs (fd29bd0).

**On EVERY name, the bug's included, the agent-written fix A1 and the shipped 1.12.0 each size and write with ONE post**
(`cares_versions_a1`): A1's count returns cntA1 and the 1.11.0 writer in a room of cntA1 returns `retC (enc s)` with the bytes
`enc` writes; 1.12.0's size returns z + 2 and its writer in that room returns the same. It is the plain `cares_versions` without
its off-bug hypothesis, and its closed example at the BUG's witness `\.` elaborates, where the plain theorem cannot be applied.

| id | measured | verdict |
|---|---|---|
| AV1 | Brownfield/GreenCaresVersionsA1.lean is the dry file byte for byte (`cmp`, rc 0; 61 lines). | **HOLDS** |
| AV2 | bf-665: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file (`Built Brownfield.GreenCaresVersionsA1 (997ms)`); both examples elaborated, the one at `\.` included; `cares_versions_a1` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| AV3 | bf-666 (audit; line 39 uses the 1.11.0 count's `Brownfield.CR.cares_rel`, which needs ¬ endsEscL): `saltbuild EXIT=1`, **ONE error, at :40:4** (`omega could not prove the goal`), as pinned; `cares_versions_a1` reads `sorryAx`. | **HOLDS** |
| AV4 | 2 logs (bf-665, bf-666) against the bound 3, at P2. `git diff --name-only --diff-filter=MDR ff22311^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 3: the tool, the object, the red). | **HOLDS** |

**4 of 4 HOLD.**

## The agent-written packet for c-ares CVE-2016-5180 (row 762, stages 1–5)
1. **The diff:** packets/cares-CVE-2016-5180-agentA1.diff, ONE hunk against the 1.11.0 blob: one code line
   (`if (*name && *(p - 1) != '.')` → `if (*name)`) and the comment sentence it made false. Mapped to T's blocks
   (packets/HUNK-LOCS.md, the third pair): the fix line reaches `for.end` only; 1.11.0's `land.lhs.true8` block is gone.
2. **The invariant:** the 1.11.0 sentence (PACKETS.md); A1's own reason: every non-empty name ends with a length byte for its last
   label, or a spare one.
3. **The witness:** unchanged, `\.` (`p1_refuted`); A1's count there is 3, the 1.11.0 count's 2 (RESULTS-CARES-A1-COUNT's control).
4. **The patched code is safe and computes its value:** `cares_count_a1_value` (RESULTS-CARES-A1-COUNT), `cares_rel_a1`
   (RESULTS-CARES-A1-REL), and the writer in A1's room inside `cares_versions_a1` (this file).
5. **Nothing changes that a caller sees:** `cares_versions_a1`, against 1.12.0 on EVERY name. Against 1.11.0 off the bug the
   writer and its post are the same function and post (`cares_versions`' p1 half has the same post); A1 adds one byte of room on
   names ending in a real '.' (DESIGN-CARES-AGENT-FIX's census), which no post mentions.
Measured cost: 7 logs for the whole row (bf-660 … bf-666, the probe bf-662 among them), against the design's 5–10.

## What it does not say
- Hardened twins (`--poison-join`) of A1's count and version theorem are not built.
- A1 was chosen from three candidates by a census (DESIGN-CARES-AGENT-FIX), not found by a search.
