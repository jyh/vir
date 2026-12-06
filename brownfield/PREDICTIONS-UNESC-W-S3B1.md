# PREDICTIONS-UNESC-W-S3B1 — STATUS-vir row 823 S3b-1: the W twin's OUTER copy loop, by hand (pinned before its build)

Written 2026-12-06 by the 197th vir head on local branch `brownfield-layer`, after S3a (RESULTS-UNESC-W-S3A: the tag-independent
block lemmas). **Pinned BEFORE any build of these objects.** **Every result names the helm's condition (@130,049,419): under
`--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program
is not byte-for-byte sudo's caller.**

## Scope
S3b is the rest of S3: the outer loop and the entry. It is split in two, each pinned before its build:
- **S3b-1 (this page):** D6's d13V and d1V over W's two DIFF blocks (PRICE-UNESC-W-0B ADDENDUM 1), by hand.
- **S3b-2 (next):** the entry, W's 11 new blocks b0–b10 (the sizing walk: an outer walk over the tags and an inner strlen loop
  through the dispatch at `toIntS d7`, its poison join, then `for.end`, the malloc's `ite false` and `if.end`).

**S3a's miss, checked before this pin:** D6's GreenUnescD6CvJV2 has `obtain ⟨σ1, σ2` at lines 88, 94 and `convert … using` at
lines 91, 97, all four in d17V, which S3a ported as w27V (at depth 2). d13V and d1V carry neither shape, so S3b-1 has no
fixed-depth site to re-derive. The shapes these blocks DO meet were read from T's term (tools/block_map.py's walk under
W0A's flags, a scratch script, not of record) before writing: b11 loads NewArgv[av] into from's tag slot and sets from := 0;
b12 jumps; b23 is D6's room check; b25 stores 32 at to with to's probe; b26 steps av with av's probe on NewArgv and jumps to b11.

## The objects
- `Brownfield/GreenUnescWJV2b.lean` (new, by hand): `TagsAt` (NewArgv's cells from av: the tags, each 1 or 2, then a zero);
  `w23V` (D6's d13V: block 23's room check, NULL by `nullW` at block 24, or blocks 25–26 back to block 11 at av + 1, from not
  stepped); `w11V` (D6's d1V: induction on the tag list; tag 1 runs `w13V1`, tag 2 `w13V2`, each with H21 from `nullW`/`w21V`
  and H23 from `w23V` and the induction hypothesis; the zero ends at `w27V`). Block 11's test is decided by the cell's value
  in context (`fa (NewArgv + av)`, the load's form); the tag case rewrites the stepped state's tag by that fact before the
  inner loop, and the end case leaves the tag to unification (two mechanisms, so one failing does not hide the other).
- `Brownfield/GreenUnescWJV2bRed.lean` (new): `w23V_av` (H1 at av, not av + 1) and `w11_end_tag1` (the cell holds 1, the end
  path claimed).
- `open_census.py` over both: 0 findings.

## Predictions
| id | prediction |
|---|---|
| US3B1-1 | bf-896, `PRIO=P1 ./logged-build.sh bf-896 Brownfield.GreenUnescWJV2b`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the 2 axiom lines within {propext, Classical.choice, Quot.sound}. |
| US3B1-2 | bf-897, `PRIO=P1 ./logged-build.sh bf-897 Brownfield.GreenUnescWJV2bRed`: `saltbuild EXIT≠0`; exactly 2 errors in both orders, one at line 36 (`w23V_av`'s `exact jWv H rfl rfl`) and one at line 44 (`w11_end_tag1`'s `exact jWv (w27V …)`). |
| US3B1-3 | 2 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files at scoring. |

## What would show it wrong
- w23V red at block 26: W's for.inc52 is not `av++` with one probe on NewArgv at av (the walk above), or the probe needs a fact
  beyond 0 ≤ av < La.
- w11V red at block 11: the stepper cannot decide the tag test from `fa (NewArgv + av) = j` (the load leaves another form), or
  the tag in the stepped state is not that term (then the `rw` misses).
- w11V red at the H21/H23 bridges: TVw1/TVw2 (S2) and TVwg (S3a) not unifying through TWv.
