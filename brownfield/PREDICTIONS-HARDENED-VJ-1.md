# PREDICTIONS — STATUS-vir row 739 V1: the HARDENED c-ares versions composition at x86 (`cares_versions_x86j`)

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before any
Lean for it. PRICE-HARDENED-VERSIONS prices V1 at 2–3 logs. Template: row 722's composition (PREDICTIONS-CARES-VERSIONS-X86,
RESULTS: VX1–VX5 HOLD). The red's site is fixed in a dated addendum after the objects exist and before the red is built.

## The objects
- `tools/mk_cares_versions_x86j.py` (committed with this pin): a COPY of tools/mk_cares_versions_x86.py with named edits only
  (`diff`: 49 changed lines): THMS → `cares_count_x86j_value` (X86Kj), `cares_p1_x86j_value_tight` (X86TightEj),
  `cares_size_x86j_value` (X86Zj), `cares_fixed_x86j_value` (X86Fj); `hbyte` appended to L2's shared binders; NAME, HEADER, DOC,
  output paths, the mutant's key. Its dry run (green and `--mutant`): rc 0; 15 shared binders (L2's 14 and `hbyte`), 14 taken by the
  slots (all but `hoff`, which only the `have`s use); own names 27/28/27/28 and explicit args 31/36/31/36 per slot; the three `have`s at
  :125, :128, :129; `exact` at :130; 137 lines (the plain 134).
- `Brownfield/S2B/Item5X86Ej.lean` and `attempts/Item5X86EjMutR.lean` by that tool.

## Predictions
| id | prediction |
|---|---|
| HC1 | Item5X86Ej cmp-equal to the dry run (137 lines); with the four programs' names mapped back to the plain ones and the `hbyte` line removed, its statement is Item5X86Ev's byte for byte (the hardening adds exactly one premise to the composition). |
| HC2 | GREEN at the first build: `cares_versions_x86j` on [propext, Classical.choice, Quot.sound]; three `have`s (L2's lines) and one `exact`; no new lemma; 0 `sorry`. |
| HC3 | **The red** (attempts/Item5X86EjMutR.lean, audit; the tool's `--mutant`: ₄, the fixed writer, at the vulnerable count's room): **ONE error**, `omega could not prove the goal`, at the `hroom` have, as for the plain (VX4); the site in the addendum. |
| HC4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a slot whose hardened statement does not fit the generator's shape (rc 2); a statement differing from the plain one in more than
`hbyte` and the four programs; an axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:58 PST, before the red is built)
- **bf-534** (`saltbuild EXIT=0`, `ticket P2`): GREEN at the first build, 0 errors in both orders, 0 `sorry`;
  `cares_versions_x86j` on [propext, Classical.choice, Quot.sound]. Item5X86Ej is 11,867 B, the size the tool's dry run printed (a
  scratch extraction of its `--print` carried one extra newline from `print` itself; the first 11,867 bytes `cmp` 0).
- **The red** attempts/Item5X86EjMutR.lean (the tool's `--mutant`; `diff` against the green: 6 lines, all ₄'s room instance).
  **HC3's site: :129:54**, the `omega` of `have hroom : z + 2 ≤ ((cntK name fn z) : Int)`, by codepoint column from the file (the
  plain VX4's :126:54, three lines lower for the header and the `hbyte` line). No prediction moves.
