# PREDICTIONS — STATUS-vir row 748, adler32_z's stage 4a: the HARDENED adler through the x86 edge (`adler_x86j`)

Pinned 2026-12-05 by the 179th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any build of it. Stages 0–3 are RESULTS-HARDENED-AJ-0 and AJ-1 (8/8 each). Template: row 746's stage 4a (PREDICTIONS-HARDENED-LJ-2,
4/4). The red's site is fixed in a dated addendum after the object exists and before the red is built.

## Measured before the pin (scratch; not predictions)
- **The dry derivation** (tools/mk_adler_cvj_s4.py into scratch, committed with this pin): X86Av under mk_adler_cvj_s123.py's
  WHOLE and RULES (read from that file, not retyped) plus `adler_x86` → `adler_x86j`; 26 tokens renamed, none twice, no plain
  name left; the self-check (names mapped back) leaves 15 changed lines: the provenance line and exactly the edits below.
- X86Av declares no term-independent name: its `envRel_cap1` is EnvAv's, reached through EnvAvj's import.
- **tools/open_census.py over the dry X86Avj: 0 findings** (5,403 declarations; closure 174 files; external Mathlib, VIRBridge
  and X86, as for the plain file's imports). `adler_x86j` and `avj_noFaultP` occur 0 times in the tree.
- No measurement build: the plain X86Av's two proofs are one G application and one rewrite, and stage 4a costs no stepping.

## The object (this pin)
`Brownfield/S2B/X86Avj.lean` by `python3 -I tools/mk_adler_cvj_s4.py . Brownfield/S2B`: `avj_noFaultP` (S3's NoFaultP for the
hardened typed instance, from `adler_cvj_safe`) and `adler_x86j` (G at the hardened instance, ONE rewrite by `avj_value_typed`),
`hbyte` on both, passed at every call (to `adler_cvj_safe`, `avj_noFaultP`, `avj_value_typed`).

## Predictions
| id | prediction |
|---|---|
| HC1 | The committed file is the dry run byte for byte (`cmp`). |
| HC2 | ONE build (target `Brownfield.S2B.X86Avj`) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `avj_noFaultP` and `adler_x86j` on [propext, Classical.choice, Quot.sound]. |
| HC3 | `adler_x86j`'s statement = `adler_x86`'s under the renames with EXACTLY the `hbyte` binder added, and `avj_noFaultP`'s likewise (token diff, the plain renamed by the generator's own rules). So the hardened adler through x86 is the plain one plus ONE premise. |
| HC4 | **The red** (attempts/X86AvjMutB.lean, audit): `hbyte` dropped from `adler_x86j`'s application of `avj_value_typed`: **ONE error**, at the argument that takes `hbyte`'s slot (rows 746/748's rule); the site in the addendum. |
| HC5 | Budget ≤ 3 logs at P2 (the green, the red, one spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
an error at G's application (a premise the hardened instance cannot meet); an axiom beyond the three; a statement differing from
the plain beyond the renames and `hbyte`; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05, after bf-630, before the red is built)
- **bf-630** (`saltbuild EXIT=0`, P2, target `Brownfield.S2B.X86Avj`): 0 errors in both orders, 0 `sorry`, 0 warnings naming the
  file; X86Avj built (1.1 s); `avj_noFaultP` and `adler_x86j` on [propext, Classical.choice, Quot.sound]. GREEN at the first
  build; the object is the dry run byte for byte (`cmp`). It ended before my job registry call (an idle queue): that call's
  empty pid was refused and no row was written (a seat card; the red runs in the foreground).
- **The red** attempts/X86AvjMutB.lean: the green X86Avj with `hbyte` dropped from line 80's application of `avj_value_typed`
  (`sed` on that line; `diff`: line 80 only). **HC4's site: :80:35**, the argument `len` in `hbyte`'s slot (ASCII before it,
  so byte and codepoint columns agree). No prediction moves.
