# RESULTS — STATUS-vir row 756: HARDENED L2 item 5 as COMPOSITIONS (pinned 3b087a5)

Scored by the 181st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_item5_j.py (3b087a5); the
object, the red and both logs (ce1a499).

**The fix packet's item 5 holds at L2 over the HARDENED terms:** `cares_item5_j` (on the domain, the hardened 1.11.0 and 1.12.0
c-ares writers satisfy the same value triple), `cares_versions_j` (off the bug, each hardened version sizes and writes with one
post) and `unesc_item5_j` (on row 704's domain, the hardened vulnerable p1 and the hardened fix p2 satisfy the same value triple).
Each is its plain twin plus `hbyte` (every cell of the read region a byte), the one premise the hardening adds, and each is
applied at closed arguments in the same file.

| id | measured | verdict |
|---|---|---|
| IJ1 | Brownfield/Item5J.lean is the dry run byte for byte (`cmp`, rc 0; 148 lines). | **HOLDS** |
| IJ2 | bf-655: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry` (case-insensitive), 0 warnings naming Item5J.lean (`Built Brownfield.Item5J (2.8s)`); `cares_item5_j`, `cares_versions_j`, `unesc_item5_j` each on [propext, Classical.choice, Quot.sound] (:146, :147, :148); the three closed examples elaborated. | **HOLDS** |
| IJ3 | bf-656 (audit of attempts/Item5JMutB.lean: ` hbyte` removed from line 50 only, 10 → 9 occurrences, 148 lines kept): `saltbuild EXIT=1`, **ONE error, at :50:3** (`Application type mismatch`: the argument `cares_p1_cvj_value … hroom` has type `(∀ j, … ≤ 255) → Triple … (eEj' q0 name) …` where `And.intro` expects the Triple), as pinned; `cares_item5_j` reads `sorryAx`, `cares_versions_j` and `unesc_item5_j` do not. | **HOLDS** |
| IJ4 | 2 logs (bf-655, bf-656) against the bound 3, both at P2 (`saltqueue: ticket P2`), the queue idle. `git diff --name-only --diff-filter=MDR 3b087a5^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` on the same paths lists 3: the tool, the object, the red). | **HOLDS** |

**4 of 4 HOLD.**

## What it says, and what it does not
- The proofs were not written: each is the plain composition under a term map the tool derived by aligning each plain value
  statement with its hardened twin (13 pairs), with `hbyte` appended as the last binder and passed at the 8 hardened calls. The
  tool's own checks (the hardened shapes are the plain ones plus a LAST `hbyte`; the reverse map) are what make "the same
  composition" a fact about the text; the build is what makes it a theorem.
- The red shows the composition passes through the hardened value theorems (each still needs `hbyte`), not that `hbyte` is
  necessary for the programs: that is the hardened files' own business (rows 745–750).
- The sudo example takes the hardened x86 witness's arguments (X86WitUnj), because the plain L2 file has no example of
  `unesc_item5`; so this L2 file imports four S2B witness modules for one `example`.
- Pre-pin census (tools/open_census.py on the dry file): the first cut had ONE finding, `encW` from GreenCaresVersions' opens
  COLLIDES with VIRC.encW (unused in the twin); the generator now cuts each named open to the names its section uses, and the
  second cut read 0. Observation for the census's owner, not fixed here: it reads a named open WRAPPED across lines as whole
  opens of its tokens (GreenUnescD6P1V's `open Brownfield.SU (…` continued on the next line). [Later: fixed by row 759, red
  first; `open_census.py --selftest` keeps the plant; over the library's 463 files the findings are unchanged (177 = 177) and
  exactly the 9 files with a wrapped open parse differently.]
- Not in scope (the row's own exclusion): a hardened `p1_value_needs_domain` twin. RefuteJ's fault witnesses are over the `_mcj`
  terms, not the cap-var instance this file composes. [Later: built by row 760 over the cap-var instance itself,
  `p1_value_needs_domain_j`, RESULTS-HARDENED-NJ-1.]
