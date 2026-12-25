# PREDICTIONS — STATUS-vir row 766 stages 2 and 3: the AGENT-WRITTEN sudo fix B1's VALUE and its VERSIONS theorem with the shipped fix

Pinned 2026-12-05 by the 182nd vir head on local branch `brownfield-layer`, BEFORE the object below exists in Brownfield/ and
before its module build. B1 (object-SUDO/unescape_packed_b1.c, DESIGN-SUDO-AGENT-FIX) is sudo 1.9.5p1's loop over k packed arguments
with upstream's escape test `from[1] != '\0'` alone; its term is T's `--movechk` TL_unesc_packed_b1_mc (row 766 stage 1).

**Stages 2 and 3 are FOLDED into one file and one pin** (DESIGN-SUDO-AGENT-FIX's route priced them apart, 3–6 logs and 1–2 logs):
the versions theorem is p1's `unesc_item5` without its domain hypothesis, about 10 lines beside the value, so a separate file would
spend a pin and a build on it alone.

## Measured before the pin (not predictions)
- **The tag map, from T's own labels** (tools/block_map.py on both .ll files, read by the generator): B1 has 14 labels, p1 13;
  B1's block 5 is `land.lhs.true`, the one added comparison (`icmp ne i32 (sext i8 from[1]), 0`), whose IR is p2's block 5 byte for
  byte; every p1 tag n ≥ 5 is B1's n + 1 under the same label (8 labels checked, numeric suffixes aside).
- **The spliced texts are p1's:** B1's default block (tools/splice_default.py at LASTTAG 12) is p1's (at LASTTAG 11) byte for byte
  (824 B), and B1's entry (tools/splice_entry.py) is p1's under FatP → FatB (422 B); the template's own `pRet` and entry are those
  splices of p1 (each asserted by the generator).
- **The dry derivation** (tools/mk_sudo_b1_value.py, committed with this pin): GreenUnescD6P1V.lean's text with the domain section
  removed (31 lines: `hitsBug`, its 3 lemmas, `NoBug`, `unesc_len_pos`), `sP`'s definition removed (`sP` and `unesc_len_pos` are
  opened from Brownfield.SP1, not copied), 34 listed replacements in the body (each asserted once: every `hnb`/`NoBug` use, the
  docstrings that name tags, the default's tag 12 → 13 twice) and 3 each in the clause and the head, every other tag numeral
  renumbered by the map (13 `goP n`, 15 TVp positions, counts asserted), 19 identifier renames
  in ONE simultaneous pass (each count printed and > 0), and d3V's domain step replaced by B1's block 5 (DV1's two arms,
  GreenUnescD6V1 lines 95–143: from[o + 1] = 0 keeps the backslash as the argument's last byte; else o + 1 < z and p1's escape
  chain runs at blocks 6–9). The claims are the value (p1's without `hnb`), `unesc_versions_b1` (p1's `unesc_item5` without
  `hnb`), `B1ValueClause` (P1ValueNoBugClause's text, its term renamed), `b1_removes_domain`, and the closed instance at DI4's V2.
- **A measurement build of the dry file** (attempts/UnescB1Probe.lean = the dry file, bf-667, audit, P2): `saltbuild EXIT=0`,
  0 errors in both orders, 0 `sorry`; `d3V`, `d1V`, `unesc_packed_b1_value`, `unesc_versions_b1` and `b1_removes_domain` on
  [propext, Classical.choice, Quot.sound]; the V2 instance elaborated; 2 warnings naming the file, at 81:23 and 87:23 (the
  `<;>` linter in d13V's two `by_cases` arms, p1's own two at its 118:23 and 124:23). So "green at the first build" is not blind
  here: the probe was the dry file itself.
- tools/open_census.py over the dry file: 0 findings (36 named opens, 23 declarations).

## The object (this pin)
`Brownfield/GreenUnescD6B1V.lean` (348 lines, namespace Brownfield.SB1) by `python3 -I tools/mk_sudo_b1_value.py`.

## Predictions
| id | prediction |
|---|---|
| BV1 | The committed module file is the dry file byte for byte (`cmp`), and so is attempts/UnescB1Probe.lean. |
| BV2 | ONE module build (target `Brownfield.GreenUnescD6B1V`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, exactly the 2 linter warnings naming the file (81:23, 87:23); the five printed theorems on [propext, Classical.choice, Quot.sound]. |
| BV3 | **The red** (attempts/UnescB1RedSpec.lean by tools/mk_sudo_b1_red.py, a once-only replacement at line 302, audit): the value's post loses its NUL, `(put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)` → `(put ua (joinS fr ff 0 zs) fu)`. `saltbuild EXIT=1`, **EXACTLY THREE errors, at 305:11** (the claim's `exact jB (d0V …)`), **318:10** (`unesc_versions_b1`'s `refine`, which applies the mutated statement) **and 334:3** (`b1_removes_domain`, the same), counted in both orders; the V2 instance applies `unesc_versions_b1`, whose statement is unmutated, so it does not red. `d3V` and `d1V` print the three axioms; the other three printed theorems read `sorryAx`. |
| BV4 | Budget ≤ 3 logs at P2 beyond the probe bf-667 (the module build, the red, one spare). No file that existed before this pin is modified under `'*.lean'` or brownfield/tools/ (`git diff --name-only --diff-filter=MDR <pin>^..HEAD`). |

## What would show this file wrong
an error in the module build that the audit did not show (an environment difference between the audit and the module); the red
at another site, at more or fewer than three, or the V2 instance among them; this file edited after the object exists, except an
addendum.
