# PREDICTIONS — STATUS-vir row 750, crc32_z's stage 4a: the HARDENED crc32 through the S2B instance and the x86 edge (`crc32_x86j`)

Pinned 2026-12-05 by the 180th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any build of them. Stages 0–3 are RESULTS-HARDENED-CJ-0 (7/7) and CJ-1 (8/8). Template: row 748's stage 4a
(PREDICTIONS-HARDENED-AJ-2, 4/5: its red FALSE as worded, which gave the rule HG5 tests). DESIGN-CRC32-HARDENED §5 prices 4a at
2–3 logs; this pin spends one more, on a second red that tests AJ-2's rule.

## Measured before the pin (scratch; not predictions)
- **The dry derivation** (tools/mk_crc32_cvj_s4.py into scratch, committed with this pin): InstCv and X86Cv under
  mk_crc32_cvj_s123.py's rule definitions (exec'd from that file's text, not retyped) plus `crc32_x86` → `crc32_x86j`; 16 and 24
  tokens renamed, none twice, no plain name left. The self-check (names mapped back) leaves exactly the provenance line and the
  edits: InstCvj 6 changed lines (`import …SrcTypedCvj`, the `hbyte` binder, its pass to `cvj_value_typed`), X86Cvj 15 (`hbyte` on
  `cvj_noFaultP` and `crc32_x86j`, passed to `crc32_cvj_value`, `cvj_noFaultP` and `crc32_cvj_compiled`; the docstring note).
- crc32's plain chain composes through an INSTANCE file (InstCv's `crc32_cv_compiled`, which X86Cv applies), where adler's X86Av
  applies G directly; so 4a here is two files. Neither declares a term-independent name (`envRel_cap2` is EnvCv's, reached
  through EnvCvj).
- **tools/open_census.py over the two dry files: 0 findings** (5,498 declarations; closures 112 and 136 files). `crc32_x86j`,
  `cvj_noFaultP`, `crc32_cvj_compiled` occur in no file of the tree.
- No measurement build: the plain proofs are compositions (one rewrite, G's lift, no stepping), and stage 4a costs no stepping.
- **The reds' sites, computed on the dry files** by a scratch script whose two controls reproduce AJ-2's measured sites on X86Avj
  (:80:35, the dropped argument's slot; :72:68, the `by` of `adler_x86j`).

## The objects (this pin)
`Brownfield/S2B/InstCvj.lean` (`crc32_cvj_compiled`) and `Brownfield/S2B/X86Cvj.lean` (`cvj_noFaultP`, `crc32_x86j`) by
`python3 -I tools/mk_crc32_cvj_s4.py . Brownfield/S2B`.

## Predictions
| id | prediction |
|---|---|
| HG1 | The two committed files are the dry run byte for byte (`cmp`). |
| HG2 | ONE build (target `Brownfield.S2B.X86Cvj`, which imports InstCvj) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the two files; `crc32_cvj_compiled`, `cvj_noFaultP` and `crc32_x86j` on [propext, Classical.choice, Quot.sound]. |
| HG3 | `crc32_cvj_compiled`, `cvj_noFaultP` and `crc32_x86j` = the plain statements under the renames with EXACTLY the `hbyte` binder inserted (token diff, the plain renamed by the generators' own rules). So the hardened crc32 through x86 is the plain one plus ONE premise. |
| HG4 | **Red A** (attempts/X86CvjMutB.lean, audit): `hbyte` dropped from `cvj_noFaultP`'s `obtain … := CVVJ.crc32_cvj_value …` (line 25): **ONE error, at :25:69** (`hlen` in `hbyte`'s slot; inside `obtain`, rows 746/748/750's one-error rule); `cvj_noFaultP` and `crc32_x86j` read `sorryAx`. |
| HG5 | **Red B** (attempts/InstCvjMutB.lean, audit): `hbyte` dropped from `crc32_cvj_compiled`'s `rw [(cvj_value_typed …).1] at hv` (line 35): **TWO errors, at :35:44** (`hlen` in `hbyte`'s slot) **and :30:102** (`unsolved goals`, the proof's `by`): AJ-2's rule for a dropped argument inside a `rw` term, on its second instance; `crc32_cvj_compiled` reads `sorryAx`. |
| HG6 | Budget ≤ 4 logs at P2 (the green, two reds, one spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
an error at G's application or at the instance's composition (a premise the hardened instance cannot meet); an axiom beyond the
three; a statement differing from the plain beyond the renames and `hbyte`; a red erring elsewhere or a different number of times;
this file edited after the objects exist, except an addendum.
