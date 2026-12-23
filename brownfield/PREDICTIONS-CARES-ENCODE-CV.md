# PREDICTIONS — STATUS-vir row 722 cares_encode stage 0b: the 1.11.0 writer's base and value ports onto its cap-var term

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE any of the four ports exists in the tree and
before any build for them. Stage 0a is green (RESULTS-CARES-ENCODE-CV0, 5/5). The template is the 1.12.0 writer's stage 0b
(PREDICTIONS-CARES-ENCODE-FIXED-CV: 5 of 6 as pinned, FV3 holding as amended after bf-433's `encW` red).

## The object (tools/mk_cares_encode_cv.py over the engine tools/cv_port.py; reds by tools/mk_cares_encode_cv_reds.py)
Row 709's four files in namespace Brownfield.CP (GreenCaresP1, the base with the instance and its equation and NO safety triple:
this is the vulnerable writer; GreenCaresP1V1; GreenCaresP1V2 `cares_p1_value`; GreenCaresP1VT `cares_p1_value_tight`) become
GreenCaresEncCv, -CvV1, -CvV2, -CvVT in namespace Brownfield.EV, over `tl_cares_encode_mcv` closed by its two caps:
`eEv' q0 name := ((eEv).subst 0 (cap name)).subst 0 (cap q0)` (Γ₀'s order, name first). 14 renames (each fires); 15 block lemmas
kept; 28 carried names; `encW` qualified as `CS.encW` at its 26 uses.

## Two engine changes, each red first, each regression-checked (every other wrapper's `--check`: 22 of 22 IDENTICAL after each)
1. **An empty tail.** The engine refused GreenCaresP1 (`the tail is not only #print axioms lines`): the file ENDS at its
   `end Brownfield.CP` line, with no `#print` lines, and the tail check (`count('\n') == prints + 1`) cannot hold at zero. Now an
   empty tail is accepted and has no prints; any other tail is judged as before.
2. **`qualify` for a lead-open name.** The opened-name census (tools/open_census.py) on the first dump found `COLLIDES encW (opened
   from Brownfield.CS) vs VIRC.encW` in V2 and VT: their sources open CS's `encW` BY NAME in a leading `open` line (carried whole),
   and the probe's imports bring `VIRC.encW`; 13 unqualified uses in each (a Python count; a grep needle read 0 on the dump, where
   the positive control proved it blind). The engine refused `qualify` for a name not declared in the source namespace. Now
   `qualify` may name a source's lead-open name from another namespace; its uses are qualified and the name is dropped from those
   open lines. After it: 0 bare and 13 `CS.`-qualified uses per file (the 1.12.0 port reads the same), and the census reads 0
   findings over the four outputs.

## Measured before this pin (the dump moved out of the tree; nothing of it is committed)
- Line counts: GreenCaresEncCv 62, -CvV1 212, -CvV2 287, -CvVT 357. Per output: carried 12 / 2 / 10 / 5, opened 2 / 1 / 5 / 4.
- The red (from the dump): line :52 changed; `eEv'_eq`'s docstring at **:55:0** (set_option + 1), its `rfl` at **:58:376**.
- The sources' logged builds: GreenCaresP1 4.3 s (bf-377), -P1V2 2.3 s (bf-380), -P1VT 3.8 s (bf-392); -P1V1's was not found by a
  search of the logs' `Built` lines.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| EV1 | `ev_chain` and the length `example` (32) close by `rfl`; `ev_default` by `rfl` against the source's `dRetC` (opened from CP). | the build |
| EV2 | `eEv'_eq` closes by `rfl` on `[propext]` at most. | the build; `#print axioms` |
| EV3 | **GREEN with the SAME tactic text:** one build of `Brownfield.GreenCaresEncCvVT` (which builds all four), `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; `cares_p1_cv_value` and `cares_p1_cv_value_tight` on the three axioms. 0 library lines, 0 new stepper rules, 0 edits to the sources, the TL files or the steppers; the engine's changes are the two above. | EXIT; errors; axioms; `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files |
| EV4 | **Budget.** ≤ 2 builds to green (≤ 3 with the red), `ticket P2`, committed sources; 0 hand edits to the generated files (`--check` 4 of 4 after the builds); each port within 6× its source's logged build where one is logged (P1 4.3 s, V2 2.3 s, VT 3.8 s), V1 under 60 s. | the logs; `--check` |
| EV5 | **MA** (attempts/CaresEncCvMutA.lean: the substitution order swapped, one line, :52): **TWO errors, both on eEv'_eq**, at **:55:0** and **:58:376**; 0 elsewhere. | the log |
| EV6 | **No MB.** The 1.12.0 tool's second red broke the safety claim's jump in the same module; this base has no claim, and V2/VT import the real base. Recorded, not built. | this file |

Builds, in order, each on committed sources: `bf-445 Brownfield.GreenCaresEncCvVT`, then `bf-446 attempts/CaresEncCvMutA.lean`
(P2, O111).

## What would show this file wrong
- a library, source, stepper or engine edit beyond the two named; an axiom beyond the three; a hand edit to a generated file;
- an `Ambiguous` error the census passed; a red whose site is not the one pinned; this file edited after the Lean files exist,
  except a dated addendum.
