# PREDICTIONS — STATUS-vir row 745, the version theorem HARDENED: item 5 at x86 over the hardened p1 and D6

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any Lean for it. After D6 (RESULTS-HARDENED-UJ-0..3) and p1 (-UPJ-0..2) hardened through x86. Template: row 705's
Item5X86Up (`unesc_x86_vT`, `unesc_item5_x86`), and row 739's hardened c-ares versions theorem (Item5X86Ej). The red's site is
fixed in a dated addendum before it is built.

## Measured before the pin (scratch; not predictions)
tools/mk_unesc_item5_x86j.py (committed with this pin) into scratch: an exact token map over the body, 14 map entries hit (`eTyU`
24, `Γu` 22, `eTyUp` 12, `Γp` 11, the rest once or twice); no token of the map's domain survives (asserted); the source's header
is left as written below one provenance line; the four edit anchors each at their count. `hbyte` occurs 6 times as a token (two
binders, three arguments, the provenance line); a `grep -o hbyte` reads 12 because the x86 hypotheses `hbytes`, `hbytes₁`,
`hbytes₂` contain it. tools/open_census.py: 0 findings. `Item5X86Upj`, `unesc_x86j_vT`, `unesc_item5_x86j` occur 0 times.

## The object
`Brownfield/S2B/Item5X86Upj.lean`: `unesc_x86j_vT` (D6 hardened on the domain: its value is user_args itself) and
`unesc_item5_x86j` (ITEM 5 at x86 for the hardened pair: the vulnerable p1's and the fixed D6's compiled runs, each through G at its
own layout, both return user_args itself or take the resource exit), each with `hbyte`.

## Predictions
| id | prediction |
|---|---|
| HV1 | Item5X86Upj committed byte-equal to the dry run, GREEN at its first build: `unesc_x86j_vT`'s and `unesc_item5_x86j`'s statements = the plain ones plus the `hbyte` binder (the names aside), the same conclusions; both on [propext, Classical.choice, Quot.sound]; 0 `sorry`. |
| HV2 | **The red** (attempts/Item5X86UpjMutB.lean, audit): `hbyte` dropped from `unesc_item5_x86j`'s application of `unesc_p1_x86j_value`: **ONE error** there; the site in the addendum. |
| HV3 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a hypothesis beyond `hbyte`; a changed conclusion; an axiom beyond the three; this file edited after the object exists, except the
addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 15:56 PST, before the red is built)
- **bf-599** (target Item5X86Upj): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; Item5X86Upj 1.2 s; `unesc_x86j_vT` and
  `unesc_item5_x86j` on [propext, Classical.choice, Quot.sound]. Each statement against its plain twin (scratch stmt_diff.py, the
  plain side's six names mapped; `unesc_item5_x86` is a term-mode proof, so its statement ends at ` :=`): the name and one inserted
  `hbyte` binder. GREEN at the first build.
- **The red** attempts/Item5X86UpjMutB.lean: ` hbyte` dropped from line 95's application of `unesc_p1_x86j_value` by `sed` (`diff`:
  line 95 only). **HV2's site: :95:84**, the first argument after the dropped one (`σ`), by the rule UJ-1's red measured (bf-583),
  derived by codepoint column from the red file. No prediction moves.
