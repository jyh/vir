# PREDICTIONS — STATUS-vir row 771 stage 1: the HARDENED A1 count's x86 stages 1–3 (typed, statics, source side)

Pinned 2026-12-05 by the 182nd vir head on local branch `brownfield-layer`, BEFORE the objects exist and before their build.
Row 765 proved A1's hardened L2 count (GreenCaresA1J); this stage carries it toward x86 as row 735 carried 1.11.0's (S2B/*Kj.lean).
The same method as row 770 stage 1 (RESULTS-SUDO-B1-X86J-1, 5/5, blind and green at the first build), here with a DROPPED block.

## Measured before the pin (not predictions)
- **The dry derivation** (tools/mk_cares_a1_x86j_s123.py, committed with this pin; row 770's counted `rep`/`seg_sub` loaded by
  path): six files from 1.11.0's hardened six. Headers replaced whole after the renames. Whole-segment renames (modules 1 and 3,
  the value claim 1, the src claim 4, T's term and `_body` 1 each, `SRCKJ` 10, `KJ` 8, `cntK` 5), then substrings `Kj` → `KA1j`
  (74) and `kj` → `ka1j` (71). TypedKA1j: the default's tag (1 edit). TransferKA1j: CK's `cntK` open → CRA1's, two docstring
  phrases (3 edits). SrcKA1j: 1.11.0's k8R dropped (9 lines: block 8, the last byte's '.' test and its read), 7 listed edits (the
  default's tag twice, the default's and len++'s statements and `goR`, block 7's docstring and its arm to 8, the claim's
  docstring), then k10R → k9R and k9R → k8R in one simultaneous pass (7).
- No `Kj`, `cntK`, `k10R`, `cares_count_cvj` or `VULNERABLE` in any body, and no `kj`/`KJ` segment.
- tools/open_census.py over the six dry files: 0 findings. 26 `#print axioms` lines across them.
- No measurement build (six mutually importing modules).

## The objects (this pin)
Brownfield/S2B/{Typed,Statics,Env,Transfer,Src,SrcTyped}KA1j.lean by `python3 -I tools/mk_cares_a1_x86j_s123.py`.

## Predictions
| id | prediction |
|---|---|
| Z1 | The six committed files are the dry files byte for byte (`cmp`). |
| Z2 | GREEN at the FIRST build (ONE `saltbuild` of the leaves `Brownfield.S2B.SrcTypedKA1j Brownfield.S2B.EnvKA1j`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the six files' own 26 printed theorems within [propext, Classical.choice, Quot.sound]. Warnings are not predicted. |
| Z3 | `ka1j_value_typed`'s value is `cntA1` and its hypotheses are `cares_count_a1_cvj_value`'s (`hK : cntA1 … < 2 ^ 31`, `hbyte`); 0 `cntK` tokens in the six. |
| Z4 | **The red** (attempts/SrcKA1jRedB8.lean by tools/mk_cares_a1_x86j_red.py, audit): the green SrcKA1j with A1's len++ lemma pointed at the default's tag, line 57 `refine goR 8 rfl …` → `refine goR 9 rfl …`, nothing else: **exactly ONE error, at :57:19** (the second `rfl`); `saltbuild EXIT=1`; `k9R`, `k5R`, `k1B` print without `sorryAx`; `k8R`, `k1R`, `k0R`, `cares_count_a1_cvj_srcInRange` read `sorryAx`. |
| Z5 | Budget ≤ 4 logs at P2. No file that existed before this pin is modified (`--diff-filter=MDR <pin>^..HEAD` from the toplevel, with an `A` control). |

## What would show this file wrong
an error at the first build; a `cntK` anywhere in the six; the red at another site, more than once, or not at all (or a failed
declaration's print read as clean: a seat card); this file edited after the objects exist, except a dated
addendum.
