# DESIGN — an AGENT-WRITTEN fix for sudo CVE-2021-3156, D6 form (STATUS-vir row 763; no Lean)

Written 2026-12-05 by the 181st vir head on local branch `brownfield-layer`. The companion of DESIGN-CARES-AGENT-FIX: the square's
part 1 asks for an agent-written diff, and the sudo packet carries upstream's. Upstream's verified hunk (`@@ -969,10 +970,22 @@`,
packets/HUNK-LOCS.md) does TWO things: the escape test gains `from[1] != '\0'`, and two room checks return NULL when user_args is
full. This note measures the first change ALONE. Nothing here is a prediction.

## The candidate (tools/sudo_fix_candidates.py; applied to p1, object-SUDO/unescape_packed.c, by exact replacement)
| id | the patch | its one-sentence reason | diff |
|---|---|---|---|
| B1 | `if (from[0] == '\\' && !isspace(…))` → `if (from[0] == '\\' && from[1] != '\0' && !isspace(…))` | a backslash escapes the next byte only when there is one | −1 +1 |

## Measured (logs/cand763-sudo-fix.out; tools/sudo_item5.py's populations and native axis; classes by item 5's own predicates)
Cases are IN (no argument hits the bug and |S| ≤ D: item 5's domain), BUG (an argument ends in a lone backslash), SHORT (no
argument hits the bug and |S| > D: the caller sized user_args short). "population A: 40403 cases; BUG 7640, IN 16382, SHORT
16381"; "population B: 20202 cases; BUG 3820, IN 16382" (B: every input at sizes |S| and |S| + 4, so every case is sized).

| population | p1 faults | p2 faults | B1 faults | B1 vs p2 (what the caller sees) | T on B1 |
|---|---|---|---|---|---|
| A | "FAULT 24021 of 40403" | "FAULT 0 of 40403" | "FAULT 20201 of 40403" | "BUG/BREAK 3820, BUG/EQ 3820, IN/EQ 16382, SHORT/BREAK 16381" | "ACCEPTED; ran 30302 (D = 0 skipped); FAULT 10100; disagrees with native on 0" |
| B | "FAULT 2019 of 20202" | "FAULT 0 of 20202" | "FAULT 0 of 20202" | "BUG/EQ 3820, IN/EQ 16382" | "ACCEPTED; ran 20202 (D = 0 skipped); FAULT 0; disagrees with native on 0" |

What the numbers say:
- **On every case sized as the caller sizes it (B), B1 never faults and equals the shipped fix, the bug's 3,820 inputs
  included**, where p1 faults on 2,019 of them and returns different bytes on the other 1,801 (RESULTS-SUDO-ITEM5's 1,801).
- **On item 5's domain B1 equals both p1 and p2** (IN/EQ 16,382 in both populations, against p2 and against p1).
- **B1 faults exactly where the caller under-sizes**: A's SHORT cases (16,381) and A's bug inputs at its short sizes (BUG/BREAK
  3,820, half of A's 7,640 BUG cases: A runs each input at sizes 0, |S| − 1, |S|, |S| + 1; that the faulting half is the short
  half is read from these counts and population B, not checked case by case). There p2's room checks return NULL.

## The choice: B1, with its sizing hypothesis stated
- **Smallest:** one condition added; its reason is one clause. It is exactly upstream's first change, without the second.
- **Its safety is conditional, and the condition is the caller's:** |S| ≤ size, the sizing equation sudo's own `set_cmnd` meets
  (D6: size = the sum of each argument's length + 1). Upstream's room checks make the function safe for ANY caller; B1 makes the
  loop correct and leaves the buffer's size to the caller. The packet must say this in its one sentence, not hide it: as a
  patch to sudo B1 suffices; as a library function p2 is the safer.
- **Cheapest to prove:** p1's value proof (`unesc_packed_p1_value`, GreenUnescD6P1V) already carries hSD (|S| ≤ size); B1 needs
  NO no-bug clause (the escape test is the bug's fix), so its value theorem is p1's minus `hnb`, plus B1's one changed block. Then
  item 5 against p2 (on |S| ≤ size, every input) is a composition with `unesc_packed_value` under `if_pos hSD`, as
  `unesc_item5` does.

## Row 766's route (PRICED; predictions first)
1. object-SUDO/unescape_packed_b1.c (B1, by script on p1, as mk_cares_a1); its .ll; T intake (16 modes); TL_unesc_packed_b1_mc;
   the agent diff against the pinned 1.9.5p1 blob; hunk_locs' fourth pair. 0 logs.
2. `unesc_packed_b1_value`: a GENERATED port of GreenUnescD6P1V's p1 value proof (373 lines) to B1's term, `hnb` removed; the
   escape test's block gains one comparison (read T's block map on both terms first). 3–6 logs.
3. `unesc_versions_b1`: B1 and p2 with ONE post on every input with |S| ≤ size, the bug's included; a closed example at V2 (the
   plain refutation's bug input), where p1 faults. 1–2 logs.

## Limits
- One candidate: the alternatives are upstream's whole hunk (p2) and B1 plus ONE room check; the note did not measure the latter.
- Row 552's and row 704's populations only.
