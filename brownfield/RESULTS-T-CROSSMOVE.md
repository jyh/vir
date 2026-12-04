# RESULTS — row 708 step 2: T's CROSS-MOVE rule, scored against PREDICTIONS-T-CROSSMOVE (pinned at 3a0fca8)

Scored 2026-12-04 by the 164th vir head on local branch `brownfield-layer`. Order of commits: **3a0fca8** the pin (with the four
fixtures and tools/cares_xm_native.py) · **0c114aa** arm A24 before the rule · **736ada1** the rule · this file (with the reading
added to cares_xm_native.py after XM6's run). No Lean in this step. **Score: 7 HOLD (XM1–XM5, XM8, XM9), 2 FALSIFIED as pinned
(XM6, XM7), both by the agreement rule's fault-kind clause on the 4 movechk terms only.**

## Verdicts
| id | verdict | the reading |
|---|---|---|
| XM1 | **HOLDS** | On 0c114aa's T, `llvm2s1.py --selftest` rc 1, `80 arms failed`, every FAIL line an A24 line: 16 each for xm_fwd, xm_out, xm_edge, xm_two and cares_encode; no other arm. |
| XM2 | **HOLDS** | On 736ada1's T, `--selftest` rc 0, `0 arms failed`. |
| XM3 | **HOLDS** | `t_unchanged.py <0c114aa's T> <736ada1's T> --list`: `files 63, runs 4032 (old: 2304 accepted, 1728 rejected), differ 448`; the files that differ are exactly the 7, each in 64 runs (rc 1). |
| XM4 | **HOLDS** | Over the 64 modes: cares_encode 32 layer ACCEPTED, 32 non-layer `outside the first subset: %conv31 = trunc i32 %24 to i8`; unescape and unescape_fixed 64 × `ptr slot user_args holds call2, which is not a region base`; xm_fwd, xm_out, xm_edge 64 ACCEPTED each; xm_two 64 × `ptr slot q holds two regions`. |
| XM5 | **HOLDS** | A24 is green on the rule's T (XM2), and it checks every value XM5 names: cells 5 + 6, cell 15, cell 1 or the fault at 19, and the five names on each of the 8 layer terms. |
| XM6 | **FALSIFIED as pinned, by the fault KIND only** | `cares_xm_native.py` (scratch run, verdict `2280 FAILURE(S)`): the model's counts exactly as pinned; native rc 0, 10,942 case blocks, 570 ASan reports, **0** disagreements; the 4 non-movechk T terms **0** each; the 4 **movechk** terms **570** each. Every one of those 2,280 is the same case, region and offset with a different kind: T faults with a READ where native and the model WRITE. See *the probe shape* below. |
| XM7 | **FALSIFIED as pinned, for the same reason** | `--mutant-model` (verdict `4 FAILURE(S)`): native and the 4 non-movechk terms disagree with the mutant on exactly its 6 cases (the red FIRES as pinned); the 4 movechk terms disagree on 576 = those 6 + the 570 probe-shaped faults, so their red reads `DOES NOT FIRE as pinned`. |
| XM8 | **HOLDS** | The mutant (one replacement: the probe condition `cross_move(v[1:])` back to `self_move(v[1:], p)`), run in a scratch mirror of brownfield/: `8 arms failed`, all `A24 xm_out … must fault at 19`, the 8 movechk runs; the mutant's term reads cell 1 (48) instead. |
| XM9 | **HOLDS** | 13 changed code lines in `_translate` (+ and − counted apart; comments and blanks excluded). object-CARES/T-cares_encode-xm.out: `8 accepted, 8 rejected of 16`, the 8 rejections at the trunc; T-cares_encode.out is unchanged. |

## The probe shape (XM6, XM7): what the falsification is, and what it is not
- **The defect is in the pinned agreement rule, not in T.** XM6's T agreement required a fault of the same kind and region. Row
  704's template (sudo_item5.py) counted a T fault as a fault; this tool was written stricter, and the strictness was not derived.
- **The cases:** the 570 names on which the writer needs exactly len + 2 bytes, run in a room of len + 1. Its last store is
  `*q++ = 0` with q at the room's end. Native (and the model) report the WRITE at offset len + 1. Under movechk, T's probe of
  `q++` fires first: the new offset len + 2 is past one-past-the-end (C's undefined pointer arithmetic, which ASan cannot see),
  so the probe's READ at offset len + 1 faults. It is the same case, region and offset, one step earlier: row 536's design.
- **A reading, added after the run (it does not change either verdict):** cares_xm_native.py now prints, per axis, how many
  disagreements have that shape. Re-run in scratch: 570 on each movechk term, **0 of any other shape on any axis**; 0 on native and
  on the non-movechk terms. So T's terms and native agree on all 10,942 cases to class, region and offset, and to kind except
  for the movechk probe.
- **Carried forward:** step 3's tool (cares_native.py) names this shape (`probe_early`) and its pin (PREDICTIONS-CARES-NATIVE)
  counts it BEFORE its run.

## Disclosed
- **A slip of conduct, no effect:** one Bash call fed an EMPTY heredoc to python3 (the shape a seat card warns
  of); the interp-feed guard refused it and nothing ran.
- **The arm was amended before the rule's commit.** Its first cut (986e303, never pushed) built the fixtures' store as
  `dict(Hs, **{int keys})`, a TypeError that only an ACCEPTED term reaches. The first red (also 80 A24 lines) never met it; the
  rule's first `--selftest` crashed on it. The rule was stashed, the arm fixed (the store by `update`, a written cell read mod 256),
  the red re-run on the fixed arm (80 A24 lines again, no other), the arm commit amended to 0c114aa, the rule restored from the
  stash (its diff compared equal to the saved copy), and only then scored.
- The population the pin names was larger than the row's plan: the census on fc2918c's T found the cross-move shape also in sudo's
  whole-function unescape and unescape_fixed (`av = NewArgv + 1`). They were pinned before the rule (XM3, XM4); with the rule
  they still stop, one store later, at malloc.

## What this does and does not change
- cares_encode (the c-ares writer, identical in 1.11.0 and 1.12.0 up to `free`; **ERRATUM E1, object-CARES/ERRATA-CARES.md:
  its `len` is 1.11.0's `int`; 1.12.0's is `size_t`**) now has a term in every layer mode. Row 708
  step 3 (the native census of the COUNT against the WRITER) and row 709 (L2) can start from it.
- The non-layer modes stop at the writer's `(unsigned char)len` (a trunc); that is T's first subset, unchanged by this row.
- No committed term changed: every file outside the 7 has the same outcome in every one of the 64 modes.
