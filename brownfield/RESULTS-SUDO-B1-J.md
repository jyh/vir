# RESULTS — STATUS-vir row 768: the AGENT-WRITTEN sudo fix B1 over its HARDENED term (pinned eba8b89)

Scored by the 182nd vir head on local branch `brownfield-layer`. The order: T's print and the generator, the measurement build of
the dry file (bf-673) and the pin (eba8b89); the object (8f3de8a) and its module build bf-674; a SPENT log bf-675 (below); the
red, committed before its build (4317e6e), and bf-676 (its log in the commit with this file).

**B1's packet holds over the hardened term, with one byte premise.** Over T's `--poison-join --movechk --movechk-formed
--cap-var` term of object-SUDO/unescape_packed_b1.c (TL_unesc_packed_b1_mcvj, closed by its two caps):
- `unesc_packed_b1_cvj_value`: `unesc_packed_b1_value`'s claim plus `hbyte` (every cell of from's region a byte), last. No
  domain clause; S fits size.
- `unesc_versions_b1_j`: B1 and p2 share one value triple over the hardened instances, on every input whose S fits size, the
  bug's included. Closed instances off the bug (the hardened x86 witness's arguments) and at the bug input V2.
- `b1_removes_domain_j`: p1's hardened value statement without its no-bug clause is FALSE for p1 (`p1_value_needs_domain_j`)
  and TRUE for B1.

| id | measured | verdict |
|---|---|---|
| BJ1 | Brownfield/GreenUnescD6B1J.lean is the dry file and attempts/UnescB1JProbe.lean byte for byte (`cmp`, both rc 0; 372 lines). | **HOLDS** |
| BJ2 | bf-674: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, exactly 2 warnings naming the file, at 78:23 and 84:23 (`Built Brownfield.GreenUnescD6B1J (3.8s)`); `eBj'_eq` on [propext]; `d3V`, `d1V`, `unesc_packed_b1_cvj_value`, `unesc_versions_b1_j`, `b1_removes_domain_j` on [propext, Classical.choice, Quot.sound]; both closed instances elaborated. | **HOLDS** |
| BJ3 | tools/check_b1j_twins.py on the committed object: 2/2 (each hardened claim = its plain twin's 9 binder groups + `hbyte` last); its `--selftest` reds both plants. | **HOLDS** |
| BJ4 | bf-676 (audit; d3V's `hbo1` deleted, line 147, nothing else): `saltbuild EXIT=1`, **ONE error, at :167:29** (`Application type mismatch`, the second `rfl` of block 5's `ite_cases`), counted in both orders (1 and 0; the plain `grep -c error` reads 1); `eBj'_eq` without `sorryAx`; `d3V`, `d1V`, `unesc_packed_b1_cvj_value`, `unesc_versions_b1_j`, `b1_removes_domain_j` read `sorryAx`. | **HOLDS** |
| BJ5 | 3 logs (bf-674, bf-675, bf-676) beyond the probe bf-673, against the bound 3 (the spare spent by bf-675), all at P2. `git diff --name-only --diff-filter=MDR eba8b89^..HEAD` from the toplevel lists 0; with `A` added, 11 (the control). | **HOLDS** |

**5 of 5 HOLD**, with one disclosed miss in the procedure:
- **bf-675 is a SPENT LOG, not a measurement.** tools/mk_sudo_b1_j_red.py refused its first run: its self-check counted the NAME
  `hbo1`, which B1's block-5 comment mentions, where it meant the `have` line. I had fired the red's build in the same message as
  the generator, so bf-675 ran on a file that did not exist (`file_sha256=MISSING`, `saltbuild EXIT=1`, no Lean ran). The
  self-check was narrowed to `have hbo1` (a check, not the mutation; the generator was added at the pin, so the MDR census
  above does not see the change, and this line is its record), the red generated, committed, and only then built (bf-676).
  Rule drawn: a build is fired in a call AFTER the one that creates its input, never beside it.

## What it says, and what it does not
- Three deltas composed on text, each built at its first try: the hardening (row 745), the agent's fix (row 766), and their
  composition here. B1's hardened term has 23 loads against p1's 21: block 5's read of from[1] and its poison load.
- The red lands on B1's NEW test: block 5 is the first block to read from[o + 1], and without its byte fact the stepper stops
  at its poison statement. The template already carried that fact (p1's blocks 5–7 read the same address), so B1's arm needed no
  new byte fact.
- L2 only. The x86 layer for B1 (hardened or plain) is row 769's price.
