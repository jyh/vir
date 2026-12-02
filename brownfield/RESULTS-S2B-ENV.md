# STATUS-vir row 573, stage 1: EnvRel, Layout and MemRel for crc32_z's S2B instance — results against PREDICTIONS-S2B-ENV (90d7899)

Written 2026-12-01 by the 127th vir head on local branch `brownfield-layer`. Everything here is local. The order:
- the survey 6bb70e8;
- the predictions 90d7899;
- LoaderB (ported by tools/mk_s2b_loader.py) and EnvCv, committed before any build (d77c4a0);
- bf-212 RED, the red first;
- F1 (414fe89);
- bf-215, in which EnvCv elaborated with no error and no sorryAx (its EXIT line was 1 from SrcCv, another target);
- the SE5 pin (c2a07e2), then bf-217;
- the receipt build bf-218 (RECEIPT below).

**Three of compile_refines_noovf's four semantic premises are discharged for crc32_z's S2B instance.**
`Brownfield.S2BE.cv_compile_noovf` holds for every store with σ.WF, Placed σ and CellsInR σ, the two caps' regions (`g` ↦ 256 and `b` ↦ Lb), inRange crc and inRange len. Every returning ⟶₂ run of `instL 0 [cap g, cap b] (eTy crc len)` is matched by a word run of S1∘S2's code. That run starts at `[scaleLay g, 256, scaleLay b, Lb]` against `scaleMem σ`, ends `done`, and has a `VRel`-related result.
- EnvRel is `envRel_cap2`, which is generic.
- Layout and MemRel are K5's `loader_ok`, ported.
- `hsrc` (SrcInRange) is the one premise left. It is a hypothesis here, and stages 2–3 discharge it.

## Scored
| id | measured | verdict |
|---|---|---|
| SE0 | bf-212: `saltbuild EXIT=1`. Its ONE compiler error is `EnvCv.lean:6:0: import VIRC.Sim2 failed, environment already contains 'VIRC.WOutL.below.cons' from Brownfield.S2B.Sim2B`. EnvCv prints no axioms line. The B chain and the originals cannot share an environment: the 126th head's sentence, now RUN. | **HOLDS** |
| SE1 | `mk_s2b_loader.py --undo` on LoaderB.lean, `diff`'d against k5/K5/Loader.lean, reads EMPTY (rc 0). The raw diff is 9 lines: the header, the import, the namespace and end, and the axioms line. The refusal control: run on a copy with the import line deleted, the tool exits rc 2 and writes nothing. | **HOLDS** |
| SE2 | In bf-212, `Brownfield.LoaderB.loader_ok` depends on `[propext, Classical.choice, Quot.sound]`. It was built at its first build, with 0 edits. | **HOLDS** |
| SE3 | F1 is ONE line out and ONE in (`git diff --stat`: 1 file, 1+, 1−), `VIRC.Compose` → `Brownfield.S2B.ComposeB`. In bf-215 StaticsCv rebuilt, and its six axioms lines read `[propext]`, as at bf-208. TransferCv (row 572) also rebuilt with no error, on its old axioms. | **HOLDS** |
| SE4 | bf-215, the first build after F1: EnvCv BUILT, with 0 errors in EnvCv.lean. `envRel_cap2` and `cv_compile_noovf` are on `[propext, Classical.choice, Quot.sound]`, with no sorryAx. EnvCv.lean is **42 lines** against ≤ 70. The EXIT=0 receipt is bf-218 (RECEIPT). | **HOLDS** (see RECEIPT) |
| SE5 | bf-217 (audit of attempts/EnvCvMutSE5.lean, one `sed` line: ρw₀ in the swapped cap order): `saltbuild EXIT=1`, **ONE error at 37:20**, as pinned (c2a07e2, the column from the file). | **HOLDS** |
| SE6 | tools/import_closure.py over brownfield, compiler, l1, l2, s3 and bridge. EnvCv's closure (85 local modules) has VIRC.Compose, S2, Sim2, NoOvf and NoOvfSrc all **out**, and Sim2B and ComposeB **IN**. The control is StaticsCv at 35f5619, read by `git show` into a scratch root; its closure has VIRC.Compose **IN**. | **HOLDS** |

## RECEIPT
**bf-232: `saltbuild EXIT=0`** (targets EnvCv, TransferCv and SrcTransfer). It has 0 errors in both orders, 0 sorryAx and 0 ofReduceBool. The axioms:
- `loader_ok`, `envRel_cap2` and `cv_compile_noovf` are on `[propext, Classical.choice, Quot.sound]`;
- StaticsCv's six are on `[propext]`.

The earlier builds that elaborated EnvCv with no error (bf-215, bf-218, bf-220, bf-222, bf-226, bf-227, bf-229–231) carried EXIT=1 from SrcCv, another target. By the build law, none of them is the receipt. **Stage 1 took 3 builds** (bf-212 red-first, bf-215, bf-232) against SE4's ≤ 3 after F1. SE5's mutant was bf-217.

## Limits
- `hsrc` is open here: this theorem is conditional on SrcInRange. Stage 2 (RESULTS-S2B-SRC-A) and stage 3 (RESULTS-S2B-SRC-B) discharge it.
- Placed (regions in [0, 2⁶⁰)) and CellsInR (every cell an in-range int) are the loader's premises, as they were for K7's router.
  They are hypotheses on the store, not facts about crc32.
- F1 changes row 571's file by one import, so StaticsCv now names ComposeB's `instL`. That is the same definition text as the
  original's, and its six theorems re-checked with the same axioms.

## Addendum 1 (2026-12-02, the 134th vir head): evidence's READ-573-574 (seat 15cddbb3dc) LOW 1 and NOTE 1, and one more line
No verdict moves. SE4 HOLDS on bf-215, the first build after F1, which elaborated EnvCv green: that is "green within ≤ 3 builds
counted from the first build after F1".
- **The RECEIPT paragraph's verb and list are wrong.** By the logs, EnvCv was ELABORATED twice: bf-212 (red, at its import) and
  bf-215 (green). The 11 builds between, and bf-232 (the EXIT=0 receipt), REPLAY bf-215 (`Replayed Brownfield.S2B.EnvCv`). The
  list also omitted bf-221, bf-224 and bf-225, which named EnvCv as a target. So "Stage 1 took 3 builds" counted two elaborations
  and one replay. Counted by RESULTS-S2B-SRC-A's rule (a build of a module is any lake build whose target closure contains it),
  EnvCv had 13 builds after F1, and the 13th, bf-232, is the receipt.
- **The two sister files count under two rules (NOTE 1).** SE4 counts elaborations of the target; SA1 counts every build whose
  closure contains the module. Each figure is right under its own rule. Neither should be compared with the other.
- **Found while answering, not in the read:** SE4's row says "The EXIT=0 receipt is bf-218". It is not. bf-218.log has no
  `saltbuild EXIT=0` line (count 0), and bf-232.log has one. The receipt is bf-232, as the RECEIPT section says.
