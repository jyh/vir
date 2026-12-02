# RESULTS — STATUS-vir row 588 stage 3: adler32_z's SrcInRange (PREDICTIONS-ADLER-SRC)

Scored by the 132nd vir head on local branch `brownfield-layer`. The pin is 9c53aa3. SrcAv.lean (tools/mk_srcav.py from
tools/SrcAv.lean.template) and SrcTypedAv.lean were committed at 462c155, before their first build.

**`Brownfield.SRCA.adler_cv_srcInRange` is GREEN at the FIRST build** (bf-296: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; SrcAv 63 s, SrcTypedAv 1.0 s).
- It states that on every store σ with `σ.R.lookup b = some Lb` and `Lb ≤ 2⁶⁰`, adler's closed cap-var instance evaluates in-range
  atoms at every configuration of its ⟶₂ run.
- `Brownfield.S2BS.av_srcInRange_typed` carries it onto the typed S2B instance.
- Both are on [propext, Classical.choice, Quot.sound], as is every printed lemma (z30, z18, z24, z18p3, z24p3, srcR_mopA, z18L,
  z16L).

## Scored
| id | measured | verdict |
|---|---|---|
| AR1 | `srcR_mopA` by `srcR_mop` and no lemma about any value, on the three axioms (srcR_mop's own). | **HOLDS** |
| AR2 | The claim takes exactly `σ.R.lookup b = some Lb` and `Lb ≤ 2⁶⁰`: **no len bound, no adler bound and no cell value**. o is bounded by the loads alone (0 ≤ o ≤ Lb at every entry). | **HOLDS** |
| AR3 | One block per declaration, except the DO16 blocks: z18, z18p1, z18p2, z18p3 and z24, z24p1, z24p2, z24p3, each walking 24 bindings (z24: 25). The four `.prim .not` tests (blocks 10, 19, 21, 26) met vstepRSN's `inR_not_const` split. No test was decided for a measure: the four loops (z10L, z18L inside z16L, z23L, z26L) are strong inductions on (Lb − o).toNat, assembled in term mode, and walk nothing. **All six bridges closed at the first build** (crc32's s4 form; tails spliced by tools/mk_srcav.py). | **HOLDS** |
| AR4 | `av_srcInRange_typed` is one application of `ST.srcInRange_transfer` with stage 2's three link lemmas, on the three axioms. | **HOLDS** |
| AR5 | No heartbeat error anywhere in bf-296, and no limit was raised. As pinned, the per-part costs are a derivation from bf-295's linear rate, NOT measured in this stage. | **HOLDS** (as a pass/fail; the ~98,000 per part is unmeasured) |
| AR6 | **Lines:** SrcAv 517 ≤ 560, SrcTypedAv 20 ≤ 25. **Builds:** 1 ≤ 8, `ticket P2`, on committed sources. Three measurement audits preceded the pin (bf-293, 294, 295). No red, so the template was not edited. | **HOLDS** |
| AR7 | `git diff --name-only --diff-filter=MDR 9c53aa3..HEAD` lists 0 files. | **HOLDS** |

## Warnings in the new files (linter, recorded rather than silenced)
- SrcAv: 18 "this simp argument is unused". These are the bridges' shared simp set, where each bridge uses a different subset.
- Four "automatically included section variable(s) unused" notes (`include hb hLb`).
- One "tactic does nothing" and one "never executed": z30's `first` fallback, as in D6's y18R.
- Two unreferenced `hoL`s.

## Reading
- **The price was read before the pin, by measurement, and two of my models were wrong.**
  - The survey's risk was right: a whole DO16 walk costs about twice the limit (bf-293).
  - Its first cure, from SrcR's genOk note, was wrong. Erasing every data value made the walk 35 % dearer (bf-294).
  - My second model, cost in proportion to the remaining text, was wrong too. The prefixes cost 20 / 38 / 49 % of the whole, which
    is linear (bf-295).
  - The linear rate set the cut: four parts of 24 bindings each, not two of 48. Half a block alone is 192,188.
- **Row 586's three practices held again:** one block per declaration, the jump states read from T's term, and one measure. They
  were joined by a fourth: measure a walk's cost before choosing its cut. Row 586's stage 3 cost 1 build, crc32's 36 (bf-208…243),
  strlcpy's 6. This one cost 1, after 3 measurement audits.
- **Limits.** As for D6, SrcInRange needs buf's region in σ, which the x86 caller supplies through EnvRel's lookup. The claim that
  no `.prim .not` was decided is a reading of vstepRSN's rule order, not a measurement.

## Next (stage 4)
adler_x86 by G at adler's instance (row 583's unesc_x86_of_gen form): `av_noFaultP` from adler_cv_safe, ONE application of
`S3.B.G.compile_x86_noovf` and ONE value rewrite. Pinned first (PREDICTIONS-ADLER-X86).
