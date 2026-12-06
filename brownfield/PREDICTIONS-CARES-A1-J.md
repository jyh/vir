# PREDICTIONS — STATUS-vir row 765: the AGENT-WRITTEN c-ares fix A1 over its HARDENED term (count value + version theorem)

Pinned 2026-12-05 by the 182nd vir head on local branch `brownfield-layer`, BEFORE the object below exists in Brownfield/ and
before its module build. A1 (object-CARES/cares_count_a1.c, DESIGN-CARES-AGENT-FIX) is c-ares 1.11.0's count with `if (*name)`
for `if (*name && *(p - 1) != '.')`; row 762 proved its count and version theorem over the PLAIN term. This row does both over
T's HARDENED term (`--poison-join`, the row 735 / row 745 pattern: every claim = its plain twin + ONE byte premise `hbyte`).

## Measured before the pin (not predictions)
- **The hardened term** `Brownfield/TL_cares_count_a1_mcvj.lean`, printed by T at the recorded hardened recipe
  (PREDICTIONS-HARDENED-KJ-0 0a) with A1's .ll: `python3 -I tools/llvm2s1.py object-CARES/cares_count_a1.O0.ll --layer --no-default
  --movechk --cap-var --poison-join --lean <ABSOLUTE path> --name tl_cares_count_a1_mcvj` (ACCEPTED, 10 blocks). Controls: the
  same command on cares_count.O0.ll reprints TL_cares_count_mcvj.lean byte for byte, and T's plain A1 recipe reprints
  TL_cares_count_a1_mc.lean byte for byte (`cmp` 0 each). Names normalised, it differs from TL_cares_count_mcvj.lean in ONE line
  (the dispatcher body); 10 loads against 12 (block 8's read of name[z − 1] and its poison load are gone), so FOUR poison
  statements (blocks 1, 2, 3, 7) against 1.11.0's five.
- **The spliced texts are the plain hardened term's:** A1's default (tools/splice_default.py at LASTTAG 8) equals 1.11.0's (at
  LASTTAG 9), so `ka1j_default : … = dRetK` (CK's) is kept; A1's closed entry (tools/splice_entry_cv.py, `name=name`) equals
  1.11.0's under FatKj → FatKA1j, and the template's right-hand side is that splice (each asserted by the generator).
- **The dry derivation** (tools/mk_cares_a1_j.py, committed with this pin): THE COUNT is GreenCaresCountCvJ.lean (row 735) under
  the A1 delta of tools/mk_cares_count_a1.py (row 762): 14 identifier renames in one simultaneous pass (each count printed and > 0),
  the chain 10 → 9 and the default's tag 10 → 9 (4), kA9 = k10 at tag 9 (3), kA8 = k9 at tag 8 jumping to kA9 (6), kA7 = k7 with
  its zero arm to tag 9 and its byte test at i8, block 7's byte facts KEPT (6), the plain `k8` (18 lines, the last byte's '.' test
  and its read) dropped, the claim's head (4) and mk_cares_count_a1.py's tail with `hbyte` passed to kA7, the control at `\.`
  (2). THE VERSIONS THEOREM is Item5J.lean's `cares_versions_j` (row 756) under mk_cares_versions_a1.py's replacements (8: cntK →
  cntA1, the count theorem, no `hoff`, `cares_rel_a1`), the example off the bug without its `hoff` argument (3), and the bug's
  witness `\.` added (GreenCaresVersionsA1's example with Item5J's three-byte `hbyte`).
- **A measurement build of the dry file** (attempts/CaresA1JProbe.lean = the dry file, bf-670, audit, P2): `saltbuild EXIT=0`,
  0 errors in both orders, 0 `sorry`, 0 warnings naming the file; `eKA1j'_eq` on [propext]; `kA1`, `kA7`,
  `cares_count_a1_cvj_value`, `cares_versions_a1_j` on [propext, Classical.choice, Quot.sound]; the three closed instances
  elaborated; `Built Brownfield.TL_cares_count_a1_mcvj (1.0s)` (the T print's first build). So "green at the first build" is not
  blind here: the probe was the dry file itself.
- tools/open_census.py over the dry file: 0 findings (40 named opens, 18 declarations).
- tools/check_a1j_twins.py (committed with this pin; mk_item5_j.py's statement parser loaded by path): `--selftest` passes (a
  planted extra binder and a moved `hbyte` each FAIL, the green holds); over the dry file 2/2 (8 and 10 plain binder groups +
  `hbyte`). AJ3 below restates it on the committed object, which AJ1 makes the same bytes.

## The object (this pin)
`Brownfield/GreenCaresA1J.lean` (294 lines, namespace Brownfield.KA1J) by `python3 -I tools/mk_cares_a1_j.py`, beside the T print
`Brownfield/TL_cares_count_a1_mcvj.lean` (committed with this pin, as printed).

## Predictions
| id | prediction |
|---|---|
| AJ1 | The committed module file is the dry file byte for byte (`cmp`), and so is attempts/CaresA1JProbe.lean. |
| AJ2 | ONE module build (target `Brownfield.GreenCaresA1J`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file; `eKA1j'_eq`, `kA1`, `kA7`, `cares_count_a1_cvj_value`, `cares_versions_a1_j` within [propext, Classical.choice, Quot.sound]; the three closed instances (the count at `\.`, the versions off the bug at "a" and at the bug's `\.`) elaborate. |
| AJ3 | `cares_count_a1_cvj_value` has exactly `cares_count_a1_value`'s hypotheses plus a LAST `hbyte`, and `cares_versions_a1_j` exactly `cares_versions_a1`'s plus a LAST `hbyte` (read from the two files' statements by script: the binder lists equal after dropping `hbyte`). |
| AJ4 | **The red** (attempts/CaresA1JRedB7.lean by tools/mk_cares_a1_j_red.py, audit): the green file with block 7's two byte facts `hb7`, `hb7'` (lines 86–87) deleted, nothing else. A1 changed block 7's test; its read still needs its fact. **Exactly ONE error, at :87:23**, the second `rfl` of kA7's `refine ite_cases rfl rfl …` (`vrunVJ` stops at the poison statement, HK6's measured rule); `saltbuild EXIT=1`; `eKA1j'_eq` and `kA1` print without `sorryAx`; `kA7`, `cares_count_a1_cvj_value` and `cares_versions_a1_j` read `sorryAx`. |
| AJ5 | Budget ≤ 3 logs at P2 beyond the probe bf-670 (the module build, the red, one spare). No file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..HEAD` from the toplevel, with an `A` control). |

## What would show this file wrong
an error in the module build that the audit did not show; a hardened claim whose hypotheses are not its plain twin's plus `hbyte`;
the red at another site, more than once, or not at all (a stepper that discharges block 7's statement from `hbyte` alone); this
file edited after the object exists, except an addendum.
