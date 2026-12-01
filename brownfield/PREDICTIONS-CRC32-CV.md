# STATUS-vir row 565: zlib crc32_z's SAFETY over T's `--cap-var` term, closed — predictions pinned before any Lean for it

Written 2026-12-01 by the 125th vir head on local branch `brownfield-layer`, after row 564 (RESULTS-T-CAPVAR 7f0e1a9).
**When this file is committed:** no Lean exists for this row beyond bf-199's probe (X86Crc32CvProbe.lean). The proof is the next
head's. The box-1 reboot (the helm, @119,073,836) falls between the two heads.

## The object
TL_crc32_cv.lean (`tl_crc32_cv crc len`, open over Γ₀ = [CAP_crc_table, CAP_buf], index 0 first). Its CLOSED instance:
`eCv' crc b len g := ((raiseT (tl_crc32_cv crc len)).subst 0 (.const (.cap g))).subst 0 (.const (.cap b))`. The dispatcher body is
closed (scope x, self), so the substitution reaches only the entry. Each memory op in the body is preceded by an inserted
`letE (ret <projection>)`, 18 in all (RESULTS-T-CAPVAR TC3).

## Predictions
| id | prediction |
|---|---|
| CC1 | **The closed instance folds.** An `eCv'_eq` by `rfl` gives the entry with the dispatcher's fix atom folded (`FatCv`), its right-hand side spliced by tools/splice_entry.py (or a substitution-aware copy of it, named), never typed. |
| CC2 | **Safety, with no new rule.** `crc32_cv_safe`, with row 557's crc32_safe statement (hlen alone, value-free) over `eCv'`, is GREEN on the three axioms. It reuses GreenCrc32's block lemmas re-targeted at FatCv. The stepper takes each inserted `letE (ret proj)` by `letRet_rule` (vstep's first alternative), so 0 library lines and 0 new rules. |
| CC3 | **Budget:** ≤ 200 hand-written lines and ≤ 6 builds, each `ticket P2` on committed sources. (Rows 555–561 took 18 builds from scratch; GreenCrc32MC's adaptation took 3.) |
| CC4 | **A red, pinned after the green and before its run:** hlen weakened to `≤ Lb + 1` gives ONE error, at the omega that discharges the entry lemma's `len ≤ Lb`. The line is pinned then. |
| CC5 | **The value follows as a row of its own** (row 556's and 561's shape), and is not in this row. |

**What would show this file wrong:** a new rule or a library line; any axiom beyond the three; a fold that needs typing by hand; a
row edited after the Lean is committed.
