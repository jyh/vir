# RESULTS — STATUS-vir row 766 stages 2 and 3: the AGENT-WRITTEN sudo fix B1's VALUE and VERSIONS theorem (pinned 8483b92)

Scored by the 182nd vir head on local branch `brownfield-layer`. The order: the generator, the measurement build of the dry file
(bf-667) and the pin (8483b92); the object (e16e598) and its module build bf-668; the red, committed before its build (46af529),
and bf-669 (its log in the commit with this file).

**B1 needs no domain, and on every caller-sized input it has the shipped fix's value.** Over T's unmodified `--movechk` term of
object-SUDO/unescape_packed_b1.c (sudo 1.9.5p1's loop with upstream's escape test `from[1] != '\0'` alone):
- `unesc_packed_b1_value`: on p1's hypotheses WITHOUT p1's domain (`NoBug`, "no argument ends in a backslash"), with S fitting
  size (|S| ≤ D), B1 returns user_args, leaves from unchanged, and leaves user_args holding S with its last byte overwritten by NUL.
- `unesc_versions_b1`: on the same hypotheses, B1 and p2 (the fix shipped in 1.9.5p2) satisfy ONE value triple, the bug's inputs
  included.
- `b1_removes_domain`: p1's value statement without its domain clause is FALSE for p1 (`SP1.p1_value_needs_domain`, by DI4's V2)
  and TRUE for B1, as one conjunction. The closed instance at V2 (`\` NUL `x` NUL `AAAA` NUL, k = 2, size 4), where p1 sticks,
  elaborates with every hypothesis by `decide`.

| id | measured | verdict |
|---|---|---|
| BV1 | Brownfield/GreenUnescD6B1V.lean is the dry file and attempts/UnescB1Probe.lean byte for byte (`cmp`, both rc 0; 348 lines). | **HOLDS** |
| BV2 | bf-668: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, exactly 2 warnings naming the file, at 81:23 and 87:23 (`Built Brownfield.GreenUnescD6B1V (3.0s)`); `d3V`, `d1V`, `unesc_packed_b1_value`, `unesc_versions_b1`, `b1_removes_domain` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| BV3 | bf-669 (audit; line 302's post without its NUL, one line differs): `saltbuild EXIT=1`, **EXACTLY THREE errors, at 305:11, 318:10 and 334:3** (each `Application type mismatch`), counted in both orders (3 and 0; the plain `grep -c error` reads 3); the V2 instance did not red. `d3V`, `d1V` print the three axioms; `unesc_packed_b1_value`, `unesc_versions_b1`, `b1_removes_domain` read `sorryAx`. | **HOLDS** |
| BV4 | 2 logs (bf-668, bf-669) beyond the probe bf-667, against the bound 3, all at P2. No file that existed before the pin is modified: `git diff --name-only --diff-filter=MDR 8483b92^..HEAD` from the toplevel lists 0 (under `brownfield/*.lean` and brownfield/tools/, and over all paths); the same command with `A` added lists the 5 new files (the control). | **HOLDS** |

**4 of 4 HOLD.** (BV2 was not blind: the probe bf-667 built the same bytes as an audit; the pin said so.) Row 766 whole: 3 logs
(bf-667..669) against the route's priced 4–8 for stages 2 and 3; stage 1 took 0.

## What it says, and what it does not
- The port's one new step is B1's block 5, the agent diff's one code line seen in the proof: at from[o + 1] = 0 the backslash is
  the argument's last byte and B1 copies it (p2's arm, DV1's text); otherwise p1's escape chain runs unchanged at blocks 6–9.
  p1's proof used its domain at exactly that point (`hlt1` from `hnb`); B1's proof takes it from the test.
- B1 has no room check, so the one hypothesis beyond p2's value theorem is the caller's sizing |S| ≤ D (sudo's set_cmnd sizes
  user_args so: DESIGN-SUDO-AGENT-FIX). Where the caller under-sizes, p2 returns NULL and B1 faults (row 763's census); this
  file says nothing there.
- The red is the spec's: it shows the value's post is load-bearing (the NUL at the end), and that both theorems built on it
  apply the stated value rather than re-proving it.
- A term-level fact the generator asserted, not a proof: B1's default block and entry are p1's byte for byte (T's text).
- Stages 2 and 3 were folded into one file and one pin (the pin says why).
