# RESULTS — STATUS-vir row 588 stage 0b: adler32_z's green port onto its `--cap-var` term (PREDICTIONS-ADLER-CV)

Scored by the 132nd vir head on local branch `brownfield-layer`. The pin is babff07. The five port files were written by
tools/mk_adler_cv.py in `x` mode and committed at f3dd719, before their first build.

**adler_safe and adler_value hold over the cap-var term.** `Brownfield.AV.adler_cv_safe` and `Brownfield.AV.adler_cv_value` are row
530's and row 534's statements with `eAdler adler b len` read as `eAv' adler b len`, the term closed by its one cap. Both are GREEN
at the first build, with the sources' tactic text, on the three axioms.

| id | verdict | receipt |
|---|---|---|
| AV1 | **HOLDS** | `av_chain`, the 30-block length `example` and `av_default` (against MC's `adRet`) close by `rfl` in bf-286. |
| AV2 | **HOLDS** | `eAv'_eq` by `rfl` on **[propext]** (bf-286, GreenAdlerCv.lean:274). |
| AV3 | **PART FALSE** (the proof claims HOLD; the "only ADDS" read does not) | bf-286 (P2): `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `adler_cv_safe` and `adler_cv_value` and every printed lemma (b16, v3, adler_cv_value1, w10, adler_cv_value_short, x16, y23) are on [propext, Classical.choice, Quot.sound]; inv_step on [propext, Quot.sound]. 0 library lines, 0 new stepper rules, and 0 edits to the five sources, TL_adler_mc, TL_adler_cv and the steppers. vrun's and vrunV's `letRet_rule` took each inserted letE, read from the green: no goal was left open and neither stepper has another letE rule. **But `git diff --name-only --diff-filter=MDR babff07..HEAD` lists ONE file, tools/hb_profile.py.** AV4's measurement tool was changed after the pin so it could read the port's files: a `set_option … in` line now joins its declaration, and modules whose opens differ each get their own `section`. The MC profiles regenerate byte-identical under the changed tool. The pin did not foresee it, as D6's did for its generator. |
| AV4 | **HOLDS** | The port's elaboration-only profile (attempts/AdlerCvHb.lean, bf-289, EXIT=0, 56 declarations, none over the limit), against the sources' (bf-285): **b18body 1.448×** (105,665 → 152,999), **x18body 1.436×**, **y24body 1.433×**, **b23 1.419×** (114,780 → 162,907, the largest, 81 % of the limit). All four sit inside 1.1–1.6×, and within 1.5 % of the (96/80)² = 1.44 model. Every other declaration is under 40,000; the largest is `eAv'_eq` at 24,003. |
| AV5 | **HOLDS** | **1 build to green** (bf-286, ≤ 2) and 4 with the two reds and the profile (bf-286 … 289, ≤ 5), each `ticket P2` on committed sources. **0 hand edits**: the generator ran once in `x` mode, `--force` was never used, and `--check` reads 5 of 5 identical. Port-to-source time ratios (bf-129 → bf-286): 27/15 = 1.8×, 2.0/1.6 = 1.25×, 2.6/2.2 = 1.18×, 14/10 = 1.4×, 16/11 = 1.45× (each ≤ 6×). Three audits measured the sources BEFORE the pin (bf-283 … 285, below). |
| AV6 | **HOLDS** | MA (attempts/AdlerCvMutA.lean, one line, :253) gave bf-287 `saltbuild EXIT=1` with **TWO errors, both on `eAv'_eq`**: :256:0 "Not a definitional equality" (the command opens at :256 with `set_option … in`) and :259:557 "Type mismatch" (the `rfl` term). adler_cv_safe (:261–270) has 0 errors. |
| AV7 | **HOLDS** | MB (two lines, :253 and :259) gave bf-288 `saltbuild EXIT=1` with **ONE error, at :270:53**: the second `rfl` of `exact jAv (b0 …) rfl rfl` (column 53 of the 56-character line). Its expected type is `Atom.eval (sA 0 … b) = some …`, which is jA's `ha'`. eAv'_eq is green, and b0 … b30 have 0 errors. |

## What happened
- **The sources were row 536's MC files, not GreenAdler … V4.** The statements are the same text, and b18's DO16 trip was already
  split there, one trip per declaration (row 536's bf-125 cure). The profile says why that mattered. In the sources, each of the four
  DO16 trip lemmas spends 53–57 % of the heartbeat limit on elaboration alone. In the port the largest spends 81 %. GreenAdler's b18
  runs two trips inline; by the same model (not measured) it would spend about twice b18body's 153,000, over the limit.
- **The profile tool's first reading was wrong, and the control caught it.** bf-283 ran Mathlib's `#count_heartbeats in` as shipped.
  It read every declaration under 321. But row 536 had seen b18 time out at 200,000.
  - The cause, read in Mathlib/Util/CountHeartbeats.lean: `#count_heartbeats in` does not set `Elab.async false` (only
    `guard_min_heartbeats` does). This toolchain elaborates a proof in its own task, so the count saw the header only.
  - bf-284 set `Elab.async false` and read 214,816–228,952 for the four trips. Four readings over the limit, in files that build
    green, meant the count now held the kernel's check as well.
  - bf-285 added `debug.skipKernelTC` (attempts only; hb_profile refuses it elsewhere) and read the elaboration alone,
    105,665–114,780, which is what the limit bounds.
  - The kernel is about half of each combined reading, and it is outside the limit.
- **The cost model was right.** A trip of 80 letOps gained 16 letE. If a step's cost is linear in what is left of the block, the trip
  costs (96/80)² = 1.44× as much. The four trips read 1.419–1.448×.
- **Two readings the pin did not predict** (neither moves a verdict):
  - `eAv'_eq` costs 24,003 against its source's 252. The source equation unfolds `raiseT` of the term. The port's equation also
    folds the closed instance's `subst` over the whole 45,607-byte term, under `maxRecDepth 200000`. It is the largest reading
    outside the trips (the next is w10's 15,200).
  - The four one-byte loops got CHEAPER: w10 0.875×, b26 0.864×, b10 0.862×, y26 0.858×. Each takes one load per trip, so it gains
    one letE. Nothing in this stage explains the drop. It is recorded, not explained.
- **The engine now names the cap count.** The two-cap text is unchanged: strlcpy reads 4 of 4 identical and D6 3 of 3. A CAPW mutant
  reads 0 of 4 and 0 of 3. The one-cap text is "closed by its one cap", "the cap in the state's cap slot", "substituted once".
- **Three items are carried by a name collision:** InvV (its binder `b0` is block lemma b0's name), inv_step and inv_mod. They are
  copied unchanged and kept by name. inv_step's port reads [propext, Quot.sound], as its source does.

## Next (stage 1)
A TypingB derivation for the cap-var term: one instance file, TypedAv, in TypedUv's shape. It has one cap, two `ofInt` binds and a
`bits 64` result. adler has no store, so crc32's store-free checker should ACCEPT the term, where it refused D6's and strlcpy's.
Pinned first (PREDICTIONS-ADLER-TYPED).

## ADDENDUM (2026-12-04, 168th vir head): a false parenthesis in AV6
AV6's "(the command opens at :256 with `set_option … in`)" is false: in attempts/AdlerCvMutA.lean the `set_option` line is :255,
and :256 is the docstring's first line. The measured site (:256:0) and the verdict stand. The rule (bf-273, bf-277, bf-287): the
declaration-level "Not a definitional equality" sits on the docstring's first line after `set_option … in`. Found by row 705's
PREDICTIONS-SUDO-P1-CV Addendum 1.
