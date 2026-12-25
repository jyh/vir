# PREDICTIONS — STATUS-vir row 770 stage 1: the HARDENED agent-written sudo fix B1's x86 stages 1–3 (typed, statics, source side)

Pinned 2026-12-05 by the 182nd vir head on local branch `brownfield-layer`, BEFORE the objects below exist in Brownfield/S2B and
before their build. Row 768 proved B1's hardened L2 value (GreenUnescD6B1J); this stage carries it toward x86 as row 745 carried
p1's (PREDICTIONS-HARDENED-UPJ-1: TypedUpj, StaticsUpj, EnvUpj, TransferUpj, SrcUpj, SrcTypedUpj; 4 of 5 HOLD, 5 logs).
Priced in PRICE-AGENT-FIX-X86 (option H).

## Measured before the pin (not predictions)
- **The dry derivation** (tools/mk_sudo_b1_x86j_s123.py, committed with this pin) writes six files from p1's six. Every file's
  header replaced whole (a provenance header added after the renames, so no rule reaches it); token rules over the six, each
  count printed and > 0: 9 explicit whole-segment renames (modules, `UPJ` → `SB1J` 9, `SRCPJ` → `SRCBJ` 10, `Γpj` → `Γbj` 16,
  p1's claim and src theorem names, T's term name and its `_body`), then the substrings `Upj` → `Bj` (128) and `upj` → `bj`
  (66). TypedBj: the default's tag 12 → 13 in a docstring (2 edits). TransferBj: p1's domain removed (the open, the binder, its
  one use, the docstring: 4 edits). SrcBj (the one per-block file): the default's tag 12 → 13 (2); 12 `goR n` and 35 `SRUpj … n sz`
  positions renumbered by n ≥ 5 → n + 1; the block lemmas y5R..y12R → y6R..y13R and H5..H11 → H6..H12 in one simultaneous pass;
  19 listed edits (block 4's successor KEPT at 5, the inner loop's new `have H5`, the tag-naming docstrings, the budget's comment);
  p2's own block-5 lemma (S2B/SrcUj.lean y5R) inserted with p2's two extra state slots dropped (6 edits). The budget on y10R
  (p1's y9R, if.end: 400,000, measured need 203,091 there) is carried unchanged.
- No `Upj`, `upj`, `UPJ`, `SRCPJ`, `Γpj`, `NoBug`, `hnb` or `p1_cvj` in any body; one p1 mention in prose (the budget's
  provenance). The new names (`bj_*`, `*Bj*`, `SRBj`, `Γbj`, `eTyBj`, `SRCBJ`) occur nowhere in S2B before this pin (`git grep`).
- tools/open_census.py over the six dry files: 0 findings. 27 `#print axioms` lines across them.
- **No measurement build.** The six files import each other, so the dry files cannot be built as one audit file; this pin is
  BLIND to elaboration, and the budget below allows for it.

## The objects (this pin)
Brownfield/S2B/{Typed,Statics,Env,Transfer,Src,SrcTyped}Bj.lean by `python3 -I tools/mk_sudo_b1_x86j_s123.py`.

## Predictions
| id | prediction |
|---|---|
| X1 | The six committed files are the dry files byte for byte (`cmp`). |
| X2 | GREEN at the FIRST build (ONE `saltbuild` of the two leaves `Brownfield.S2B.SrcTypedBj Brownfield.S2B.EnvBj`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; each of the 27 printed theorems within [propext, Classical.choice, Quot.sound]. Warnings are NOT predicted (not measured on the template either). |
| X3 | `bj_value_typed` (TransferBj) has `unesc_packed_b1_cvj_value`'s value binders (no `hnb`) and `unesc_b1_cvj_srcInRange` (SrcBj) p1's src binders unchanged: its statement assumes nothing about the domain (read from the two files after the build). |
| X4 | **The red** (attempts/SrcBjRedB5.lean by tools/mk_sudo_b1_x86j_red.py, audit): the green SrcBj with B1's NEW block-5 lemma pointed at the WRONG block, line 113 `refine goR 5 rfl …` → `refine goR 6 rfl …` (block 6's code at block 5's state), nothing else: **exactly ONE error, at :113:19** (the second `rfl`: the state's tag is 5, not 6); `saltbuild EXIT=1`; `y13R`, `y10R`, `y3B` print without `sorryAx`; `y5R`, `y3R`, `y1R`, `unesc_b1_cvj_srcInRange` read `sorryAx`. |
| X5 | Budget ≤ 4 logs at P2 (the build, the red, two spares: this pin has no probe). No file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..HEAD` from the toplevel, with an `A` control). |

## What would show this file wrong
an error at the first build (X2 is then FALSIFIED, whatever the fix); a domain hypothesis anywhere in the six; the red at another
site, more than once, or not at all; this file edited after the objects exist, except a dated addendum.
