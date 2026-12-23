# PREDICTIONS — STATUS-vir row 768: the AGENT-WRITTEN sudo fix B1 over its HARDENED term (value, version theorem, the domain)

Pinned 2026-12-05 by the 182nd vir head on local branch `brownfield-layer`, BEFORE the object below exists in Brownfield/ and
before its module build. Row 766 proved B1 (upstream's escape test `from[1] != '\0'` alone) over the PLAIN term; this row does
the same over T's HARDENED term (the row 745 / row 765 pattern: every claim = its plain twin + ONE byte premise `hbyte`, last).

## Measured before the pin (not predictions)
- **The hardened term** `Brownfield/TL_unesc_packed_b1_mcvj.lean`, printed by T at p1's recorded hardened recipe
  (PREDICTIONS-HARDENED-UPJ-0 0a) with B1's .ll: `python3 -I tools/llvm2s1.py object-SUDO/unescape_packed_b1.O0.ll --layer
  --no-default --movechk --cap-var --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_unesc_packed_b1_mcvj`
  (ACCEPTED, 14 blocks). Control: the same command on unescape_packed.O0.ll reprints TL_unesc_packed_mcvj.lean byte for byte.
  Names normalised, B1's hardened term differs from p1's in ONE line (the dispatcher body); 23 loads against 21 (block 5's read
  of from[1] and its poison load), 8 stores, 0 `FAULT`.
- **The texts the template keeps are B1's too:** the default (tools/default_block_cv.py) equals p1's hardened default (896 B,
  the template's `upjRet` is that text), and the closed entry (tools/splice_entry_cv.py, two caps) equals p1's under FatUpj →
  FatBj (each asserted by the generator).
- **The dry derivation** (tools/mk_sudo_b1_j.py, committed with this pin): GreenUnescD6P1CvJV.lean (row 745) under row 766's B1
  delta restated on the hardened text: 3 head edits, 37 listed replacements in the body (every `hnb`/`NoBug` use, the tag-naming
  docstrings and comments, the default's tag 12 → 13 twice), 13 `goUpj n` and 15 TVupj positions renumbered by the map from
  T's labels, 22 identifier renames in one simultaneous pass over the body and the claims (each > 0), and d3V's domain step
  replaced by B1's block 5 (row 766's arm, hardened names, `vrunVJ`; block 5 reads from[o + 1], whose fact `hbo1` the template
  already has in context before block 4). THE CLAIMS: `unesc_packed_b1_cvj_value` (the template's claim without `hnb`),
  `unesc_versions_b1_j` (Item5J's hardened p1 version theorem without its no-bug hypothesis, over B1's term; 8 replacements) with
  Item5J's closed instance minus its no-bug argument, `B1ValueClauseJ` (NeedsDomainJ's `P1ValueNoBugClauseJ` text over B1's term),
  `b1_removes_domain_j`, and the closed V2 instance on `p1_value_needs_domain_j`'s own arguments (`hbyte` over V2's nine cells).
- **A measurement build of the dry file** (attempts/UnescB1JProbe.lean = the dry file, bf-673, audit, P2): `saltbuild EXIT=0`,
  0 errors in both orders, 0 `sorry`; 2 warnings naming the file, at 78:23 and 84:23 (the `<;>` linter in d13V's two `by_cases`
  arms, the template's own two); `eBj'_eq` on [propext]; `d3V`, `d1V`, `unesc_packed_b1_cvj_value`, `unesc_versions_b1_j`,
  `b1_removes_domain_j` on [propext, Classical.choice, Quot.sound]; both closed instances elaborated;
  `Built Brownfield.TL_unesc_packed_b1_mcvj (1.6s)`. So "green at the first build" is not blind here.
- tools/open_census.py over the dry file: 0 findings (48 named opens, 24 declarations).
- tools/check_b1j_twins.py (committed with this pin; check_a1j_twins.py's comparison loaded by path): `--selftest` passes (a
  planted extra binder and a dropped `hbyte` in the claim each FAIL, the green holds); over the dry file 2/2 (9 plain binder
  groups + `hbyte`, each). BJ3 restates it on the committed object, which BJ1 makes the same bytes.

## The object (this pin)
`Brownfield/GreenUnescD6B1J.lean` (372 lines, namespace Brownfield.SB1J) by `python3 -I tools/mk_sudo_b1_j.py`, beside the T
print `Brownfield/TL_unesc_packed_b1_mcvj.lean` (committed with this pin, as printed).

## Predictions
| id | prediction |
|---|---|
| BJ1 | The committed module file is the dry file byte for byte (`cmp`), and so is attempts/UnescB1JProbe.lean. |
| BJ2 | ONE module build (target `Brownfield.GreenUnescD6B1J`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, exactly the 2 `<;>` linter warnings naming the file, at 78:23 and 84:23; `eBj'_eq`, `d3V`, `d1V`, `unesc_packed_b1_cvj_value`, `unesc_versions_b1_j`, `b1_removes_domain_j` within [propext, Classical.choice, Quot.sound]; both closed instances elaborate. |
| BJ3 | `unesc_packed_b1_cvj_value` = `unesc_packed_b1_value`'s binder groups + `hbyte` last, and `unesc_versions_b1_j` = `unesc_versions_b1`'s + `hbyte` last (names and types, whitespace-normalised; tools/check_b1j_twins.py reads 2/2 on the committed object). |
| BJ4 | **The red** (attempts/UnescB1JRedB5.lean by tools/mk_sudo_b1_j_red.py, audit): the green file with d3V's fact `hbo1` (line 147) deleted, nothing else. Its first use is B1's NEW block 5. **Exactly ONE error, at :167:29**, the second `rfl` of block 5's `refine ite_cases rfl rfl …` (`vrunVJ` stops at the statement; the rule p1's own red measured one block later, HP5 :191:29); `saltbuild EXIT=1`; `eBj'_eq` prints without `sorryAx`; `d3V`, `d1V`, `unesc_packed_b1_cvj_value`, `unesc_versions_b1_j`, `b1_removes_domain_j` read `sorryAx`. |
| BJ5 | Budget ≤ 3 logs at P2 beyond the probe bf-673 (the module build, the red, one spare). No file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..HEAD` from the toplevel, with an `A` control). |

## What would show this file wrong
an error in the module build that the audit did not show; a hardened claim whose binders are not its plain twin's plus `hbyte`;
the red at another site, more than once, or not at all; this file edited after the object exists, except an addendum.
