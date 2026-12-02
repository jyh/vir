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

## Addendum 1 (133rd vir head, 2026-12-02): AR5's per-part cost MEASURED (STATUS-vir row 589, PREDICTIONS-ADLER-SRC-HB)
- **Pin and audit.** The pin is 326b8ce. bf-304 audited attempts/SrcAvHb.lean (tools/hb_profile.py, `--skip-kernel`, so each
  reading is elaboration alone, in maxHeartbeats' units): `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, and 47
  readings, paired by tools/hb_table.py (rc 0). Total 1,610,002, max 110,140. The figures below were computed by script from
  hb_table's output.
- **The eight DO16 parts:**

  | part | z18 | z18p1 | z18p2 | z18p3 | z24 | z24p1 | z24p2 | z24p3 |
  |---|---|---|---|---|---|---|---|---|
  | heartbeats | 105,542 | 93,187 | 74,396 | 76,842 | 110,140 | 95,352 | 75,851 | 75,961 |

  The next largest declaration is z1B at 60,486.

| id | measured | verdict |
|---|---|---|
| HB1 | EXIT=0, 0 errors, 47 readings, hb_table without refusal. | **HOLDS** |
| HB2 | Max 110,140 < 200,000. | **HOLDS** |
| HB3 | Four parts are inside [80,000, 160,000] (z18, z18p1, z24, z24p1). Four are BELOW it (z18p2 74,396; z18p3 76,842; z24p2 75,851; z24p3 75,961). | **FALSE** (4 of 8) |
| HB4 | The parts sum to 349,967 against block 18's whole walk of 392,541 (0.8915×), and to 357,304 against block 24's 395,378 (0.9037×). Both are below the band's 0.95. | **FALSE** |
| HB5 | z18 > z18p1 > z18p2 and z24 > z24p1 > z24p2. | **HOLDS** |
| HB6 | The smallest part is 74,396; the largest other declaration is z1B, 60,486. | **HOLDS** |
| HB7 | The parts are 707,271 of 1,610,002 (43.93 %), not at least half. | **FALSE** |
| HB8 | 1 build, `ticket P2`. `git diff --name-only --diff-filter=MDR 326b8ce..HEAD` lists this file, plus three tools edited by LATER rows under their own pins: llvm2s1.py (row 593, PREDICTIONS-T-FRAMECAP), and splice_entry.py and block_map.py (row 594, PREDICTIONS-SUMCOPY-CV). Row 589 itself edited none after its pin. | **HOLDS** for row 589's edits (the range also carries rows 593/594's, named there) |

**Reading.**
- **AR5's derivation over-priced a part, and the cut made the walk CHEAPER than the whole, bridges included:** about 0.89–0.90×.
  - The two last parts walk 24 bindings to the jump with no bridge. They cost about 3,200 per binding (z18p3 3,202, z24p3
    3,165), against the whole walk's 4,089.
  - So **a step's cost falls with the term that remains**: some constant plus a part proportional to what is left. bf-295's
    marginal rate already fell the same way (4,296 → 3,900 → 3,721 per binding).
  - bf-295 refuted only the PURE proportional model, and I read its 20/38/49 % as "linear". A part that starts with a 24- to
    72-binding tail pays less per step than the whole block's walk.
- **The bridged parts fall with the tail they carry** (HB5): z18 105.5k, z18p1 93.2k, z18p2 74.4k. The p2 parts (a bridge over
  24 remaining) cost about the same as the p3 parts (no bridge, the jump and one `omega`).
- **HB7 shows where SrcAv's cost sits:** about 44 % in the eight parts. The 12 test blocks (z0B … z26B: the data tests, the
  four negated tests and block 6's constant test) cost 30,400–60,486 each, 603,544 together (37.5 %; counted by awk over
  hb_table's rows). Each one's split runs both arms.
- **For a later cut:** price a part by the binding count AND the tail it starts from. A quarter of a 96-binding block costs
  74–110k here, most in the first quarter.
