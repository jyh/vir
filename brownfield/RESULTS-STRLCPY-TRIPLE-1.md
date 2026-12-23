# STATUS-vir row 537, stage 1: strlcpy's chain and copy loop — RESULTS

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, against PREDICTIONS-STRLCPY-TRIPLE-1 (SA1–SA5,
pinned at 4621373 before any strlcpy proof). The builder was not the predictor (the 118th head wrote the predictions).

## The result
- **`Brownfield.SL.strlcpy_of_b8` is GREEN** (bf-133, `saltbuild EXIT=0`, 0 errors in both orders) on [propext, Classical.choice,
  Quot.sound]. From strlcpy's entry, over T's unmodified `--movechk` term TL_strlcpy_mc, with the frame
  `RegionAt s Ls fs ∗ RegionAt d Ld g`:
  `Triple (RegionAt s Ls fs ∗ RegionAt d Ld g) (eStrlcpy d s dsize) (PostS s d Ls Ld fs)`, given `0 ≤ dsize ∧ dsize ≤ Ld`, hnul
  (`∃ k : Int, 0 ≤ k ∧ k < Ls ∧ BitVec.ofInt 8 (fs (s + k)) = 0`) and **block 8's triple as a premise** (`H8T`), which stage 2 owes.
- **The copy loop** `Brownfield.SL.s2` is GREEN on the same three axioms. It works by induction on nleft (k + 1 = nleft), with the
  invariant o_src = o_dst = o, o + nleft = dsize, 0 ≤ o and `NoZ s fs o` (no zero byte in src[0, o), in the term's `ofInt 8`
  reading). One trip (blocks 2, 3, 5) is one induction step. The break (3 → 4 → 7) and the count's end (2 → 6 → 7) both reach
  block 8.
- **What block 8 receives** (`At8`) is the count's end OR a copied zero:
  - the count's end: nleft = 0, NoZ o, and o = dsize − 1 (or o = 0 when dsize = 0);
  - a copied zero: nleft ≠ 0 and 1 ≤ o ≤ Ls.
- **dsize is read as `ds.toNat` throughout**, so the claim needs no `dsize < 2^64`. The entry derives `(ofInt 64 dsize).toNat ≤ Ld`
  from `dsize ≤ Ld` by a case split on dsize < 2^64. The hypotheses stay the price note's three; hLs is stage 2's (the return's
  `sub nsw`).

## Scores
| id | measured | verdict |
|---|---|---|
| SA1 | `sl_chain` (`= chain 0 (splitN 64 …).1 (splitN 64 …).2`), `(splitN 64 …).1.length = 15` and `sl_default` (`(splitN 64 …).2 = slRet`, block 15's body copied from the term) all close by `rfl` (bf-133). | **HOLDS** |
| SA2 | `s2` closes by induction on nleft (`k + 1 = nl.toNat`), with the four conjuncts above: `0 ≤ o` stands in for nleft ≤ dsize, which it gives with o + nleft = dsize. The break uses `ite_cases`; the nonzero arm reads its byte with `of_decide_eq_false` and `sext8_ne`. Each step is one trip, with 0 `set_option`. **0 lines changed** in Stepper, StepperV, Green and TL_strlcpy_mc (`git diff --quiet 4621373 HEAD`, rc 0; the control GreenStrlcpy1 reads rc 1). The four helpers (`noz_zero`, `noz_succ`, `noz_lt`, `sext8_ne`) are facts about bytes, none of them a Triple rule. | **HOLDS** |
| SA3 | The file contains no `ldL`, `ldR` or `stR` (`grep -c`: 0), and it is green. By type, only `ldL` can take a load at src's capability, and only `ldR`/`stR` an access at dst's; `ld1` needs a one-region frame. So `vstep`'s `first` chose them. This is read from the rules' statements: the log prints no rule trace. | **HOLDS** |
| SA4 | **The pinned mutant** (`attempts/StrlcpyMutSA4.lean`) is one line under SL → SLmut: s2's `NoZ s fs o →` becomes `True →`, which keeps the binder count so the run measures the content, not an intro shift. **bf-134 RED, 4 errors:** s2 :107 (the zero case's hand-off to block 8), s2 :113 (`noz_lt`, the src bound's derivation), s2 :126 (the IH's `noz_succ`) and **s0 :144** (the entry supplies `noz_zero`). That is the author's expectation, committed before the run (e14d91f). NoZ is load-bearing at three sites besides the bound, and the red reaches s0. **The axis control** (`StrlcpyMutSA4b.lean`, one line: the `have hoLs` deleted) gives **bf-135 RED, ONE error**, s2 :115 at `refine ite_cases`. `vrunV` stopped before the branch, at the src probe load, whose o + 1 − 1 < Ls omega cannot prove. That expectation was also committed before the run (a079336). LIMIT: no stuck goal is printed, so "stopped at the src probe load" is a difference argument. | **FALSE as written** (fails elsewhere too: the block-8 hand-off, the IH and s0). The mechanism HOLDS on the axis control |
| SA5 | **4 builds (bf-132 … bf-135) ≤ 6**, each `ticket P2`, each on committed sources (28b82d8, de95172, e14d91f, a079336). They split as 1 red of my own (bf-132: one parse error, a missing paren in eStrlcpy_eq; s2 closed in that run on three axioms), 1 green (bf-133) and 2 mutant runs. Home-path hits: LEAN_PATH traces in the red logs, redacted by the card's recipe before any `git add`; 0 after. **Lines: 175 > 170.** | **FALSE as written** (lines, by 5); builds HOLD |

## Stage 1, whole
- **GreenStrlcpy1.lean**: 175 lines. It holds the state, `PostS`, `TS`, `NoZ`, `At8` and `H8T`, then four byte facts, the loop,
  block 0 and the entry. No library line moved.
- **N2 (READ-536), measured before the proof:** block 3 carries its tail 4× in the term (RESULTS-T-MOVECHK Add. 1). That cost no
  heartbeat: one trip steps one decided path (2 probe tests, 3 loads, 1 store), and bf-133 built in 2.4 s.
- **Risks (a)–(c) of the price note:**
  - (a) the zero test through `sext i8 → i32` cost one 2-line lemma (`sext8_ne`);
  - (b) the existential post is stage 2's;
  - (c) region choice with both regions live cost nothing (SA3).

## What this does NOT claim
- **The safety triple itself.** `strlcpy_of_b8` assumes `H8T`: the NUL store, the scan, and the return's `sub nsw` are stage 2's.
  Stage 2 discharges `H8T` and composes the claim; until then nothing here says strlcpy is safe.
- That T is correct. T stays untrusted; the proof is about the term it prints.
- That the post's value is meaningful: PostS says src is unchanged and dst holds SOMETHING. strlcpy's copy is not specified.

**What would show this file wrong:** a figure that does not re-drive from the logs and shas named, or a mutant that is not the
one-line change shown by `diff` against GreenStrlcpy1 under the namespace map.
