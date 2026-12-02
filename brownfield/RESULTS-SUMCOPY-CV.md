# RESULTS — STATUS-vir row 594, stage 0b: sum_copy's green triple and value over its frame-cap term (PREDICTIONS-SUMCOPY-CV)

Scored by the 134th vir head on local branch `brownfield-layer`. The pin is b420088. Brownfield/GreenSumCopyFcv.lean was committed
with the pin, before its first build. The fixes are F1 and F2 (146d3ee) and F3 (8956228), each named before the build it fed.

**bf-311: `saltbuild EXIT=0` at the THIRD build of the target** (Brownfield.GreenSumCopyFcv, `ticket P2`). It has 0 errors in both
orders and no `sorry`. GreenSumCopyFcv built in 6.6 s. The two earlier builds were red at one site:
- bf-306 (EXIT=1): :157:72, a whnf timeout at 50M heartbeats at the block-4 jump's `rfl`, and :204:58, greenF's docstring above its
  `set_option` lines. F1 and F2 were the fixes.
- bf-308 (EXIT=1): the SAME :157:72. An unmoved site meant the step itself was the cost, not a budget running out.
- bf-309 was a measurement, not a build of the target: `mode=audit` of attempts/SumCopyB4Probe.lean (EXIT=1 by design). It cut
  block 4 after each step at 8M. c1–c5 pass; the jump's `rfl` timed out with v explicit (c6) and inferred (c7). The cause was that
  `simp only [Atom.subst]` cannot see through the folded `stL`/`st0F`. So each step wrapped the state in one more `Atom.subst`,
  17 in block 4. F3 adds `stL_subst` and `st0F_subst` (closed atoms, in FatF_subst's form) to every simp list.
- bf-310 was withdrawn while queued. Its log has no EXIT line, so it counts as no run.

| id | measured | verdict |
|---|---|---|
| CV1 | GREEN at build 3 of 3 (bf-306 red, bf-308 red, bf-311 green), judged by `saltbuild EXIT=0`, 0 errors in both orders and no `sorry`. Every red's site was read before its fix, and each fix is named above. My stated expectation of a first-build green was WRONG. None of the three named risks was a site: `eSf'_eq` by `rfl`, the ite counts at tag 6, and the `simp only` after `letRet_rule` all passed. The two real sites (the folded state's substitution layers, and the docstring order) were not on the list. | **HOLDS, at its bound** |
| CV2 | `greenF`, `loopF` and `loopF_exit` are on [propext, Classical.choice, Quot.sound]; `eSf'_eq` is on [propext] (bf-311.log, lines 1984–1987). | **HOLDS** |
| CV3 | greenF's four hypotheses (`hn1`, `hn2`, `hL`, `hf`) are greenL's (TLGreen2.lean:72), word for word. The precondition adds `∗ RegionAt pb 16 g`. `PostF` is `PostL`'s conjunct with `RegionAt p L f` replaced by `RegionAt p L f ∗ (fun σ' => ∃ g, RegionAt pb 16 g σ')`. `g` is a parameter with no hypothesis about the frame's contents. | **HOLDS** |
| CV4 | 3 builds of the target. The file is 266 lines (≤ 280). The stage changed one existing file, GreenSumCopyFcv.lean, by F1–F3 only: a diff of b420088..8956228 with the simp-list lines removed shows only `st0F` moved up, the two new `_subst` lemmas, and the options moved above the docstring. **Read by the letter, the range carries two more things, as SY6 stated of its own range.** One is row 589's RESULTS-ADLER-SRC Addendum 1 (38612de: 40 lines appended, 0 deleted). The other is one audit build of a new probe file (bf-309). | **HOLDS** (stage-scoped, as SY6 read its twin) |

## Reading
- **The frame-cap term carries the alloc proof.** greenF is TLGreen/TLGreen2's proof, step for step, with the pin's four named
  differences. The one extra cost was measured (bf-309): the folded state gained one `Atom.subst` per step, 17 by block 4, and
  the jump's `rfl` timed out on it. Whether the alloc proof's state pays the same was not measured.
- **The second red was the evidence.** F1 changed every simp before :157:72 and the site did not move. That is what sent the
  head to a cut probe and not to a bigger budget (memory: a seat card; a seat card).
- **Lint, not error:** bf-311 prints 105 `This simp argument is unused` warnings in GreenSumCopyFcv.lean. F1 and F3 put the subst
  lemmas into every list, including lists where they do not fire. No warning is an error, and none was suppressed.
- **Stage 0b closes the value half of sum_copy's S2 term.** Stage 2 (statics, env, transfer, row 595) states `sf_value_typed` from
  greenF's exact statement.
