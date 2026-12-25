# PREDICTIONS — STATUS-vir row 770 stage 2: the HARDENED B1 THROUGH x86, and its version theorem at x86 with the shipped fix

Pinned 2026-12-05 by the 182nd vir head on local branch `brownfield-layer`, BEFORE the objects below exist and before their
build. Stage 1 (RESULTS-SUDO-B1-X86J-1, 5/5) built B1's typed, statics, env, transfer and source side; this stage applies G, as
row 745 did for p1 (PREDICTIONS-HARDENED-UPJ-2, 3/3; VUJ-1, 2/3).

## Measured before the pin (not predictions)
- **The dry derivation** (tools/mk_sudo_b1_x86j_s4.py, committed with this pin; stage 1's token rules loaded by path):
  - S2B/X86Bj.lean from X86Upj: 6 listed edits (the open, two binders, three uses of p1's domain, two docstrings), then the
    renames (`unesc_packed_p1_cvj_value` 1, `UPJ` 2, `Γpj` 23, `unesc_p1_x86j_value` 5, substrings `Upj` 32 and `upj` 20 over
    both files).
  - S2B/Item5X86Bj.lean: ONLY Item5X86Upj's `unesc_item5_x86j`, renamed `unesc_versions_b1_x86j`, without p1's domain (4 edits,
    and the open), B1's x86 value in place of p1's; it IMPORTS Item5X86Upj for D6's `unesc_x86j_vT` (never redefined in the
    shared S2BX namespace). B1's layout (₁) is over `Γbj`/`eTyBj`; p2's (₂) keeps `Γuj`/`eTyUj`.
- No `Upj`, `upj`, `UPJ`, `NoBug`, `hnb`, `p1_x86j` or `p1_cvj` in either body (the import of Item5X86Upj aside); one p1 mention
  in prose (X86Bj's NoFaultP docstring names its source text).
- tools/open_census.py over the two dry files: 0 findings. 4 print lines: `bj_noFaultPV`, `unesc_b1_x86j_value`, its
  `#stmt_id` against G, and `unesc_versions_b1_x86j`.
- No measurement build (the two files import stage 1's modules and each other's chain).

## The objects (this pin)
Brownfield/S2B/X86Bj.lean and Brownfield/S2B/Item5X86Bj.lean by `python3 -I tools/mk_sudo_b1_x86j_s4.py`.

## Predictions
| id | prediction |
|---|---|
| Y1 | The two committed files are the dry files byte for byte (`cmp`). |
| Y2 | GREEN at the FIRST build (ONE `saltbuild` of `Brownfield.S2B.Item5X86Bj`, which builds X86Bj): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `bj_noFaultPV`, `unesc_b1_x86j_value`, `unesc_versions_b1_x86j` within [propext, Classical.choice, Quot.sound]; the `#stmt_id` line prints. Warnings are not predicted. |
| Y3 | Neither file has a domain hypothesis: `unesc_b1_x86j_value` and `unesc_versions_b1_x86j` take `hseg hSD` where p1's took `hseg hnb hSD` (0 `NoBug`/`hnb` tokens, read after the build). |
| Y4 | **The red, backwards** (attempts/Item5X86BjRedP1.lean by tools/mk_sudo_b1_x86j_s4_red.py, audit): Item5X86Bj with B1's x86 value replaced by the VULNERABLE p1's (`unesc_b1_x86j_value ua fr size k` → `unesc_p1_x86j_value ua fr size k`, line 62, one line), whose statement needs the domain B1 does without. **Exactly ONE error, at :62:76** (`Application type mismatch`: `hSD` where p1's theorem wants `hnb : NoBug …`); `saltbuild EXIT=1`; `unesc_versions_b1_x86j` reads `sorryAx`. |
| Y5 | Budget ≤ 4 logs at P2 (the build, the red, two spares). No file that existed before this pin is modified (`--diff-filter=MDR <pin>^..HEAD` from the toplevel, with an `A` control). |

## What would show this file wrong
an error at the first build; a domain hypothesis in either file; the red at another site, more than once, or not at all; this
file edited after the objects exist, except a dated addendum.
