# PREDICTIONS-DN-X86-WIT-HEADER — STATUS-vir row 879: the D4 witness files' headers, formatted (pinned before the builds)

Written 2026-12-07 by the 238th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-1063 … bf-1066.**
Comment-only. No Lean statement, proof or definition changes.

## The defect (found by the 235th head)
`tools/mk_wit_dn.py` (row 855) built its probe's text as `'''<header>''' + TAG + '''<body>''' % dict(…)`. In Python `%` binds
before `+`, so only the body literal was formatted. The header's seven placeholders (`%(LB)d`, `%(AB)s`, `%(NZ)d`, `%(LD)d`,
`%(DV)d`, `%(AD)s`, `%(P)s`) shipped as literal text, on header lines 3–5 of four generated files:
`attempts/WitDnProbe.lean`, `Brownfield/S2B/X86WitDn.lean`, `attempts/X86WitDnRedL.lean`, `attempts/X86WitDnRedS.lean`
(`git grep -l` over brownfield's `.lean` files reads exactly these four). M2's port (`mk_wit_dn_m2.py`) carries none.

## The fix (in this pin)
- The header literal gets its own `% dict(LB=…, AB=…, NZ=…, LD=…, DV=…, AD=…, P=…)`.
- `--probe` now refuses its output if any `%(NAME)d` or `%(NAME)s` survives.
- **Backward mutant, run before this pin:** the fixed generator with the header's `% dict(…)` removed (guard kept) exits 2,
  "an unformatted %(NAME)d/s placeholder survives", and writes no file.
- **Before-reading:** `--probe` into scratch differs from the tree's `attempts/WitDnProbe.lean` at lines 3–5 only. The new
  header reads: base 11 bytes at 0x0C000000, 10 nonzero; dest 2 cells of 170 at 0x0D000000; `eTyDn 11 4 2`.

## The plan (4 logs; the row priced the erratum above 5)
1. Replace `attempts/WitDnProbe.lean` with the regenerated probe. Audit it: **bf-1063**.
2. `--promote logs/bf-1063.log --outdir <scratch>`. Replace the three promoted files.
3. Build X86WitDn and the four library modules that import it (closure from the tree's import lines): X86WitDnRun,
   X86WitDnGround, X86WitDnMain, X86VersionsDnM2Wit: **bf-1064**. The six `attempts/` importers are other rows' audits
   and are not re-run.
4. The two reds: **bf-1065** (RedL), **bf-1066** (RedS).

## Predictions (scored by `python3 -I tools/score_wit_dn_header.py <this pin>`; every expected value read from an older log)
| id | prediction |
|---|---|
| H1 | bf-1063: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; its own six bare axiom rows equal bf-984's. |
| H2 | bf-1064: `saltbuild EXIT=0`; 0 errors; 0 `sorry`; each of the five modules is `Built`; each module's axiom rows equal those in the newest earlier log that built it (bf-985, bf-989, bf-991, bf-993, bf-1061). |
| H3 | bf-1065: `saltbuild EXIT=1`; error sites equal bf-986's (one: 230:11); no other error; no abort. |
| H4 | bf-1066: `saltbuild EXIT=1`; error sites equal bf-987's (three: 66:34, 248:61, 255:59); no other error; no abort. |
| H5 | No placeholder in the four at HEAD. Control: at this pin each carries the same nonzero count (7, on 3 lines). No brownfield `.lean` file carries one at HEAD. |
| H6 | Each of the four differs from this pin's bytes at the header lines only: the probe at lines 3–5; the three promoted files at lines 2–5 (line 2 names bf-1063 in place of bf-984). |
| H7 | The three promoted files read "green at bf-1063;". |

**The scorer's dry drive at this pin** (`SCORE_NEW` set to the row-855 logs in place of the new ones): H1, H3, H4 and H7 HOLD
on the old logs. H2 FAILS (bf-985 built 1 of 5). H5 and H6 FAIL (the tree is not yet changed). Swapping the two reds' logs
fails H3 and H4. Scoring bf-983 (the row-855 red probe) as the probe fails H1.
The dry drive also caught two defects in the scorer before this pin: audit logs print the file's own axiom rows BARE (no path),
and the count is 7 placeholders per file, not the 3 lines `grep -c` reads.
