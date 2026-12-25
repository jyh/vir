# RESULTS-CARES-WHOLE-X86-S3S — STATUS-vir row 801, the stage-3 SKELETON for the whole of c-ares `ares_create_query`

Scored 2026-12-06 by the 190th vir head against PREDICTIONS-CARES-WHOLE-X86-S3S as pinned and its two addenda. Four logs:
bf-796, bf-798, bf-800 and bf-801. **As first pinned: SK1 and SK2 FALSE (b4), SK3 not reached, SK4 FALSE (4 logs against
2). After ADDENDUM 2: all four re-pinned predictions HOLD.**

## Verdict
Stage 3 for the whole now has its frame, `SRW`, over sW's 24 slots, and the three helpers. Five blocks are in range:
- the return (b55);
- the three exits (b53 EBADNAME, b5 ENOMEM, b54 the out-cell stores and success);
- b4, the size computation with TWO of the whole's four selects. This is S3a's `vrunRSNJS` run on the whole's own selects,
  with no hand step.

Two things the 30-block port must carry, each found by a red log:
1. The helper's default in-range proof (`hinr`) times out on a state whose BitVec payload holds arithmetic. Pass
   `inR_of_noPrim rfl` there.
2. The stage-3 stepper splits a CONSTANT test, so a block lemma must close every successor the TERM names.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| SK1 (as pinned) | bf-796 `EXIT=1`, 3 errors (`^error:` form), all at 71:18 and 71:51 (b4's jump): the default `hA` could not be synthesized, with deterministic timeouts at 200,000 heartbeats. w55R, w53R, w5R, w54R green. | **FALSE** |
| SK2 (as pinned) | w4R read `sorryAx`. | **FALSE** |
| SK1' (ADDENDUM 1) | bf-798 `EXIT=1`, one distinct error at 71:51: the jump's `rfl` was asked to match a state tagged 5. No timeout: ADDENDUM 1's change held. | **FALSE** |
| SK1'' (ADDENDUM 2) | bf-800 `Brownfield.S2B.SrcWj0`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 15 s. Each of the five lemmas on `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| SK2'' | w4R closed inside SK1'': `vrunRSNJS` stepped both b4 selects, then each jump closed by H6 or by w5R. | **HOLDS** |
| SK3'' | Built after bf-800 read EXIT=0. bf-801 `attempts/SrcWj0Red.lean`: `saltbuild EXIT=1`, ONE error (`:L:C: error` 1, `^error:` 0), at **17:124**, "Application type mismatch" at the successor's state (retval 16 against the 15 b5 sets). | **HOLDS** |
| SK4'' | 4 logs: bf-796 and bf-798 spent, bf-800 green, bf-801 red. | **HOLDS** |

## What the reds taught (each change one line, by `diff`, in tools/mk_cares_whole_s3_skel.py's addenda)
- **ADDENDUM 1.** `hinr`'s simp rewrites BitVec payloads. A state that has computed in its bits slots needs
  `inR_of_noPrim rfl`, which is structural. The four blocks whose states hold only the frame's variables and constants
  passed with the default.
- **ADDENDUM 2.** The L2 chain DECIDES T's constant `true` test after b4 (GreenCaresWholeJS3b `w4n`: block 6). The stage-3
  stepper SPLITS it, so the unreachable ENOMEM arm is an obligation too. S3b and S3c must expect it at every constant test.

## Limits
- Five of 56 blocks. None reads or writes through an Int offset that needs a bound: those blocks are S3b's (the port) and
  S3c's (header, question, OPT), with the invariant of PLAN-CARES-WHOLE-X86-S3 §3.
- w54R's stored value is a `toIntU 32` of a truncated buflen. It passed, so the store rule takes no range premise on the
  value. That is now measured on this block.
