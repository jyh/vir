# RESULTS — STATUS-vir row 722 cares_encode stage 3: the 1.11.0 writer's SrcInRange (PREDICTIONS-CARES-ENCODE-SRC, pinned 643da08)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_src.py (643da08,
15:34:33); SrcEv and SrcTypedEv written by the tool, each cmp-equal to the pre-pin dry run, committed before any build (bd0be4d,
15:34:33); bf-450.

**GREEN at the first build** (bf-450: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; SrcEv 64 s, SrcTypedEv 0.95 s).
`SRCW.cares_p1_cv_srcInRange` (the 1.11.0 writer's closed cap-var instance is in range at every configuration of its ⟶₂ run, on
every store where name's region has Ln ≤ 2⁶⁰, q0 free) and `S2BS.wv_srcInRange_typed` are on the three axioms. **Every premise
of S2B's compile_refines_noovf for c-ares 1.11.0's writer is now discharged.**

| id | measured | verdict |
|---|---|---|
| WR1 | `cares_p1_cv_srcInRange (q0 name) (Ln) (σ) (hf) (hLn : Ln ≤ 2 ^ 60)`: exactly hf and hLn; no label bound (`hlab` is the value's, not this claim's). | **HOLDS** |
| WR2 | f14R closes by `srcR_mopW` (the replaced lemma); every other block lemma closes with SrcFv's text under the map (no error anywhere), including blocks 16 and 18. | **HOLDS** |
| WR3 | f8R, f19R, f4R as in SrcFv (the generator changed none of their text). | **HOLDS** |
| WR4 | `wv_srcInRange_typed`: one application of `ST.srcInRange_transfer`. | **HOLDS** |
| WR5 | 1 build, `ticket P2`; SrcEv 466 lines, SrcTypedEv 21 (the dry run's); no heartbeat option in either file. | **HOLDS** |
| WR6 | `git diff --name-only --diff-filter=MDR 643da08..HEAD -- '*.lean' brownfield/tools/` lists 0 files; every printed lemma on the three axioms. | **HOLDS** |

**6 of 6 HOLD.** SrcEv's 21 warnings are SrcFv's 21 lints (the same count, by the same needle over each log). A first count of
SrcEv's warnings used the needle `file:line: warning`, but this log writes `warning: file:line`, so it read 0: a false zero, caught
before it reached this file.

**What this stage shows.** The vulnerable writer is in range without any bound on its labels: the checked `len++` that would
overflow on a label of 2^31 bytes is a STUCK run, not an out-of-range atom, so the claim takes the same two hypotheses as the
fixed writer's.

**Next: stage 4** (X86Ev), pinned (PREDICTIONS-CARES-ENCODE-X86) after this file.
