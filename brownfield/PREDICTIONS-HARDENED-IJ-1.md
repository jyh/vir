# PREDICTIONS — STATUS-vir row 756: HARDENED L2 item 5 as COMPOSITIONS (`cares_item5_j`, `cares_versions_j`, `unesc_item5_j`)

Pinned 2026-12-05 by the 181st vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any build of it. The plain item-5 theorems at L2 (`cares_item5`, GreenCaresItem5; `cares_versions`, GreenCaresVersions;
`unesc_item5`, GreenUnescD6P1V) are compositions of value theorems, and every one of those value theorems has a hardened twin of
the same shape over the cap-var instance with `hbyte` LAST (rows 745–750). The hardened x86 item-5 and version theorems exist
(Item5X86Ej, Item5X86Upj, the x86j version file); their L2 compositions do not. This row writes them. The red's site is computed on
the dry file below.

## Measured before the pin (scratch; not predictions)
- **The dry derivation** (tools/mk_item5_j.py, committed with this pin). Typed: the row's seven value-theorem pairs and the three
  new names. Derived and checked by the tool: each hardened value statement, its `(hbyte : …)` binder removed, aligns with its
  plain statement with only equal-length identifier replacements, and the removed binder is the LAST; the replacements give the
  term map (13 pairs: the 7 theorem names and `eCares → eEj'`, `eCaresFixed → eFj'`, `eCount → eKj'`, `eSize → eZj'`,
  `eUnescPacked → eUj'`, `eUnescPackedP1 → eUpj'`); each hardened binder list is the plain one plus `hbyte`. Each composition is
  the plain statement and proof under the map, `hbyte` appended as the last binder (one binder text per composition: c-ares over
  name's region `Ln fn name`, sudo over from's region `Lf ff fr`) and passed to every hardened call after exactly the plain
  twin's explicit argument count (2 + 4 + 2 = 8 insertions). The reverse check passed: each output statement and proof, the
  insertions removed and names mapped back, equals the plain one token for token.
- **The closed examples.** c-ares: the plain files' own examples (`\.` for cares_item5, "a" for cares_versions) under the map,
  plus an hbyte argument from ONE template that the tool first checked equal to the green hardened control's argument (SZ6 in
  GreenCaresSizeCvJ, at `\.`), its cell count read from the list's `def` (bC 3, bA 2). sudo: the plain L2 file has no example of
  `unesc_item5`, so the arguments are the hardened x86 witness's (X86WitUnj's call of `unesc_item5_x86j`), taken by binder name:
  `pbSc p0Z 4 1 16 2 gSc fnZ [1] szUn kUn neUn segUn noBugUn sdUn hbyteZ`.
- **tools/open_census.py over the dry file.** First cut: ONE finding, `encW` (opened from Brownfield.CS, copied from
  GreenCaresVersions' opens) COLLIDES with VIRC.encW; it is unused in the twin. The tool now cuts each named open to the names
  its section uses (every dropped name printed). Second cut: **0 findings** (62 named opens, 3 declarations). Observation, not
  fixed here: the census reads a named open WRAPPED across lines (GreenUnescD6P1V's `open Brownfield.SU (…` / `  put_snoc …)`)
  as whole opens of its tokens; the cut removes the wrap from this file.
- Axioms of every component, read from its green log: [propext, Classical.choice, Quot.sound] for all seven hardened value
  theorems (bf-540, bf-541 ×3, bf-648, bf-650, bf-651) and the three plain compositions (bf-380, bf-398, bf-650).
- No measurement build: each proof is the plain composition (no stepping).

## The object (this pin)
`Brownfield/Item5J.lean` (148 lines, namespace Brownfield.I5J) by `python3 -I tools/mk_item5_j.py`.

## Predictions
| id | prediction |
|---|---|
| IJ1 | The committed Item5J.lean is the dry run byte for byte (`cmp`). |
| IJ2 | ONE build (target `Brownfield.Item5J`) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming Item5J.lean; `cares_item5_j`, `cares_versions_j`, `unesc_item5_j` each on exactly [propext, Classical.choice, Quot.sound]; the three closed examples elaborate (part of the green: a failing example is an error). |
| IJ3 | **The red** (attempts/Item5JMutB.lean, audit): Item5J.lean with ` hbyte` removed from line 50 only (`cares_item5_j`'s `cares_p1_cvj_value` call): **ONE error, at :50:3** (a type mismatch: the call still takes `hbyte`, so its type is a function into the Triple over `eEj' q0 name`); `cares_item5_j` reads `sorryAx`, `cares_versions_j` and `unesc_item5_j` do not. |
| IJ4 | Budget ≤ 3 logs at P2 (the green, the red, one spare). No file that existed before this pin is modified under `'*.lean'` or brownfield/tools/: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
an error in a composition (a hardened value theorem whose shape is not the plain one plus `hbyte`, which the tool's check
would have had to miss); an example that does not elaborate; an axiom beyond the three; this file edited after the object
exists, except an addendum.
