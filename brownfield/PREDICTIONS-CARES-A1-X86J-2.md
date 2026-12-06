# PREDICTIONS — STATUS-vir row 771 stage 2a: the HARDENED A1 count THROUGH x86, and A1's version theorem at x86

Pinned 2026-12-05 by the 182nd vir head on local branch `brownfield-layer`, BEFORE the objects exist and before their build.
Stage 1 (RESULTS-CARES-A1-X86J-1, 4/5) built A1's typed, statics, env, transfer and source side. This stage applies G (as row 735
stage 4a did for 1.11.0's count) and composes the version theorem at x86 (as row 739 V1 did for 1.11.0 and 1.12.0). The closed
witnesses and main sides (row 735's 4b/4c, row 739's V2/V3) are stage 2b, not this pin.

## Measured before the pin (not predictions)
- **The dry derivation** (tools/mk_cares_a1_x86j_s4.py, committed with this pin; stage 1's rules loaded by path):
  - S2B/X86KA1j.lean from X86Kj: 4 listed edits (CK's `cntK` open → CRA1's, three docstring phrases that call the count 1.11.0's).
  - S2B/Item5X86EA1j.lean from Item5X86Ej: 9 listed edits, tools/mk_cares_versions_a1.py's at L2 restated at x86 (the theorem
    renamed `cares_versions_a1_x86j`; `hoff` gone, its binder and its one use; `cares_rel` → `cares_rel_a1` with its import and
    open; the docstring's room). 1.11.0's writer, 1.12.0's size and writer are row 739's theorems, untouched.
  - renames over both: `cares_count_cvj_value` 1, `KJ` 2, `cntK` 16, `cares_count_x86j_value` 5; substrings `Kj` 33, `kj` 43.
- No `Kj`, `cntK`, `hoff`, the 1.11.0 relation applied, or a 1.11.0 count name in either body.
- tools/open_census.py over the two dry files: 0 findings. 4 print lines: `ka1j_noFaultPV`, `cares_count_a1_x86j_value`, its
  `#stmt_id` against G, `cares_versions_a1_x86j`.
- No measurement build.

## The objects (this pin)
Brownfield/S2B/X86KA1j.lean and Brownfield/S2B/Item5X86EA1j.lean by `python3 -I tools/mk_cares_a1_x86j_s4.py`.

## Predictions
| id | prediction |
|---|---|
| W1 | The two committed files are the dry files byte for byte (`cmp`). |
| W2 | GREEN at the FIRST build (ONE `saltbuild` of `Brownfield.S2B.Item5X86EA1j`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `ka1j_noFaultPV`, `cares_count_a1_x86j_value`, `cares_versions_a1_x86j` within [propext, Classical.choice, Quot.sound]; the `#stmt_id` line reads IDENTICAL. Warnings are not predicted. |
| W3 | `cares_versions_a1_x86j` has `cares_versions_x86j`'s binders minus `hoff`, with `cntA1` for `cntK` (0 `hoff`/`cntK` tokens in either file, read after the build). |
| W4 | **The red, backwards** (attempts/Item5X86EA1jRedRel.lean by tools/mk_cares_a1_x86j_s4_red.py, audit): line 121's room bound rebuilt on 1.11.0's relation, `have h := cares_rel_a1 name fn z` → `have h := Brownfield.CR.cares_rel name fn z` (which needs the off-bug hypothesis A1 does without; one line). **Exactly ONE error, at :122:4**, `omega` with only an implication in context; `saltbuild EXIT=1`; `cares_count_a1_x86j_value` prints clean, `cares_versions_a1_x86j` with `sorryAx` (an axiom line on this red log is read only beside its errors: a seat card). |
| W5 | Budget ≤ 4 logs at P2. No file that existed before this pin is modified (`--diff-filter=MDR <pin>^..HEAD` from the toplevel, with an `A` control). |

## What would show this file wrong
an error at the first build; an `hoff` or `cntK` in either file; the red at another site, more than once, or not at all; this
file edited after the objects exist, except a dated addendum.
