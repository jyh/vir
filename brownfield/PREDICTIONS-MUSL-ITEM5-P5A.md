# PREDICTIONS-MUSL-ITEM5-P5A — STATUS-vir row 860, P5a: v1.1.1's spec `walk1` and the DOMAIN of musl's packet part 5 in Lean, checked against native (pinned before its build)

Written 2026-12-07 by the 225th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**
P5a is PRICE-MUSL-ITEM5 (a)'s first step (priced 1–2 builds). **B1's ASSUMED contract binds every statement:** `end` and `src`
are offsets into base's region, 0 ≤ src ≤ end = the message's length.

## What P5a states
- **`walk1`, v1.1.1 read as a function.** v1.1.1 has no iteration counter (`for (;;)`), so `walk1` takes FUEL: `none` means
  no end within that many iterations. Its room test is `b + 1 > cap` against space clamped to 256, which never shrinks as
  dest advances. The other branches are v1.1.2's `walk` text (Brownfield/DnSpec.lean).
- **The domain's two clauses, at v1.1.2's bound `dnBound en` = (en + 1) / 2.**
  - END (`dnEnds1`): v1.1.1 ends (a zero byte or a refusal) within the bound.
  - COPY (`dnFits1`, along walk1's own branches): every label v1.1.1 copies there keeps |out| + b + 1 ≤ min(space, 254).
  - `dnDom1` is both. It is an `abbrev`, so `decide` finds its instance.
- **The three checks of tools/dn_item5_domain.py, re-run on the generated text**, one example per check per census case, each
  by `decide +kernel`:
  - C1: `dnDom1` holds exactly where the NATIVE class is AGREE.
  - C2: where native v1 returns, `dnOut1` at fuel `en` is that return and dest's `space` cells.
  - C3: in the domain, `dnSpec1` at `dnBound en` is `some (dnSpec …)`; off it, where v1 returns, it is not.
- Each right side is NATIVE (C1's class, C2's outcome) or the other Lean spec (C3), never a Python mirror's.

## Measured before the pin (no Lean)
- **Both versions, natively** (object-MUSL/dn-spec1-860.out, `--native1`). The generator runs v1 and v2 on all 611 census
  cases and classifies each pair by dn_census.py's own `classify`. The counts equal dn-census.out's run 3, and the generator
  REFUSES otherwise:
  - TARGETED: AGREE 6 · BOUND 1 · CLAMP 2 · HANG 1 · OVERFLOW 1.
  - POPULATION: AGREE 585 · HANG 12 · OVERFLOW 3.
- **The mirror against native.** The mirror is `spec1`/`fits1`/`dom1`, a transliteration of the Lean text. 0 failures over:
  - C1: 611 cases;
  - C2: 594 native v1 returns (591 AGREE, CLAMP 2, BOUND 1);
  - C3: 591 cases in the domain, and 3 off it where v1 returns (T3, T4, T11).
  On all 13 cases where native v1 HANGs, the mirror has no end at fuel `en`.
- **The control, `--mutant v1room`.** walk1 and fits1 are given v1.1.2's shrinking room test (cap − |out|). There are 4
  failures, all C1, at exactly the census's 4 OVERFLOW cases (T1, P051, P259, P522). rc 1.
- **The generator edit changed no v1.1.2 byte.** `--lean` regenerated into scratch is `cmp`-equal to Brownfield/DnSpec.lean.
- **Both `--lean1` outputs** (the spec and the mutant), regenerated into scratch, are `cmp`-equal to the pinned files.
- **open_census.** 0 findings on DnSpec1.lean and DnSpec1Red.lean (8 declarations). The mutant has 8 REDECLARED: the same 8
  names, by construction. It is never imported beside DnSpec1.
- 0 home paths in the six new or edited files (this one included).

## Why C2 uses fuel `en` (a reading for P5c, not a theorem here)
v1.1.1's branch at offset p depends on p alone: the room test is against the constant clamped space, and `ln` only feeds the
return. Every iteration starts at a p < en: src < en, a jump's j < en, and a copy's q = p + b + 1 < en. So a walk that
revisits a p never ends, and a walk that ends does so within `en` iterations. C2 states each native return at fuel `en`.

## The objects
- **`tools/dn_spec.py`**, its v1.1.1 mode:
  - the mirror `spec1`, `fits1`, `dom1`;
  - `--native1 BUILD [--mutant v1room]`;
  - `--lean1 BUILD OUT [--mutant v1room]`, which REFUSES unless the head examples' native facts hold: T1 OVERFLOW, T6's v1
    return 3 with "a" NUL-ended, T2's v1 HANG.
  v1.1.2's `--native` and `--lean` are unchanged in their output.
- **`Brownfield/DnSpec1.lean`** (generated; 3,387 lines by wc, 354,309 B; imports Brownfield.DnSpec; namespace
  Brownfield.DNS). It holds:
  - the definitions `walk1` and `fits1` (structural recursion on the fuel), `dnSpec1`, `dnOut1`, `dnBound`, `dnEnds1`,
    `dnFits1` and `dnDom1`;
  - 5 head examples: D1 ¬dnDom1; D2 dnDom1 and its v1 return 3; D3 ¬dnDom1 and `dnSpec1 … endD3.toNat = none`, with
    DNH.v1_diverges_D3 as the theorem;
  - 611 C1, 594 C2 and 594 C3 census examples.
  That makes 1,804 examples by `decide +kernel`. 260 lines carry `set_option maxRecDepth 200000 in` (each example of a case
  whose message or space is over 64).
- **`attempts/DnSpec1Red.lean`** has 4 reds at small stores. Each changes one value or flips one membership:
  - R1 (C2): D2's v1 return is 4.
  - R2 (C1, the END clause alone): T11 is stated in the domain.
  - R3 (C1, the COPY clause alone): D1 is stated in the domain.
  - R4 (C3 off the domain): T11's v1.1.1 at fuel `en` is stated equal to v1.1.2's spec.
- **`attempts/DnSpec1MutV1Room.lean`** (generated by `--lean1 --mutant v1room`; 3,389 lines). It differs from DnSpec1.lean
  in the two room tests and a 2-line header note.
- **`object-MUSL/dn-spec1-860.out`** holds the two `--native1` runs.

## Predictions
| id | prediction |
|---|---|
| P5A-1 | DnSpec1.lean and the mutant equal fresh `--lean1` regenerations (`cmp` 0), and DnSpec.lean equals a fresh `--lean` regeneration (`cmp` 0). All three are measured before the pin. They are re-measured at scoring from the pinned generator. |
| P5A-2 | bf-1008, `PRIO=P1 ./logged-build.sh bf-1008 Brownfield.DnSpec1`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, a `Built Brownfield.DnSpec1` line, 0 home paths. |
| P5A-3 | If P5A-2 fails, it fails as a RESOURCE limit (maxRecDepth, deep recursion, heartbeats) at a large example, never as a false example. A false example would be a finding. At C2 or C3 it would be a transcription defect: the Lean text and the mirror differ on a case the mirror and native agree on. At C1 it would be a finding about the domain itself. |
| P5A-4 | bf-1009, `PRIO=P1 ./logged-build.sh bf-1009 attempts/DnSpec1Red.lean`, ends `saltbuild EXIT=1` with no abort. It has exactly 4 errors, by the union of both orders and by plain `grep -c error`, at lines 13, 16, 19 and 22 (R1–R4). Each carries the needle `proved that the proposition` (`grep -F`; S1a's DS4 read ``Tactic `decide` proved that the proposition …``). |
| P5A-5 | **The definition control.** bf-1010, `PRIO=P1 ./logged-build.sh bf-1010 attempts/DnSpec1MutV1Room.lean`, ends `saltbuild EXIT=1` with no abort. It has exactly 5 errors, at lines 90, 109, 448, 1563 and 2989: D1's head example and the C1 examples of T1, P051, P259 and P522. The sites were derived from the file by a script reading the `--native1 --mutant v1room` FAIL list. Each carries the needle of P5A-4. No C2 or C3 example and no other C1 example reds. |
| P5A-6 | 3 logs (bf-1008..1010). That is one over the price's 1–2: the definition mutant is a control the price did not name. |
| P5A-7 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists exactly `brownfield/tools/dn_spec.py`. The generator is modified at the pin; no other existing file is edited. |

## What would show the design wrong
- A C1 example false in the green file: the domain, as two clauses at the bound, is not where the versions agree on that case.
- A census example needing anything but `decide +kernel`. walk1 and fits1 are structural on the fuel, never well-founded.
- The mutant redding a C2 or C3 example, or missing an OVERFLOW case. Either would mean the C1 examples do not separate
  v1.1.1's room test from v1.1.2's, which is the one difference part 5's domain is about.

## LIMITS
- The census's cases only (lengths 1..12 over a 10-byte palette, seed 834, plus the 11 targeted, three of them 255 to 257 bytes),
  space ≥ 0. The domain is CHECKED here, not proved: P5b proves its half that matters (walk1 = dnSpec in the domain).
- C2 compares the return value and dest's cells, not the reads.
- The fuel-`en` reading above is an argument, not a Lean theorem.
