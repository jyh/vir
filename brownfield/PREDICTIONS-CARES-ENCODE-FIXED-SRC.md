# PREDICTIONS — STATUS-vir row 722 cares_encode_fixed stage 3: the writer's SrcInRange (the fourth premise of S2B's compile_refines_noovf)

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE SrcFv or SrcTypedFv is drafted (in scratch or
in the tree) and before any build for them. Stages 0a, 0b, 1 and 2 are green (RESULTS-CARES-ENCODE-FIXED-CV0, -CV, -TYPED,
-STATICS). Templates: this row's cares_count stage 3 (SrcKv, 7/7) and p1's (SrcUp, row 705), with their practices: one block per
declaration, jump states read from T's own term, successors as hypotheses, loops assembled in term mode.

## What the block map shows (`python3 -I tools/block_map.py object-CARES/cares_encode_fixed.O0.ll --layer --no-default --movechk
## --cap-var --all-ops`, read whole before this pin; SUMMARY blocks=33 loads=23 stores=6 m=49 not_conditions=6)
- **State:** `CS.sC k rv ln t m p q0 name b15 b31`: rv a `bits 32` word (retval), ln a `bits 64` word (the label length), t the
  Int offset into q0 (q), m and p Int offsets into name (name.addr and p), two state bools (b15, b31).
- **Counted by a script over the map** (not typed): 6 NEGATED tests (blocks 4, 8, 12, 19, 23, 27), 6 data tests (0, 1, 5, 11, 16,
  22), 2 state-bool branches (10, 21), 9 movechk guards `eq[x + 1, 0]` (2, 13, 15, 18, 24, 25, 26, 29, 31), 2 jump states holding
  `not[cmp]` (9, 20), 23 loads (20 from name, 3 q0 probes in 18, 25, 31), 6 stores into q0 at t (18, 25, 31, one per guard branch),
  one unchecked `bin add 64` (14, len++) and one `cmp ult 64` (16). **No checked op**, so SrcRW's `srcR_mopW` is not needed.
- **Three loops:** the COUNT loop at block 8 (8 → 9 → 10 → 11 → 12 → 13 → 14 → 15 → 8, p += 1 or 2, len += 1), the COPY loop at
  block 19 (19 → … → 25 → 26 → 19, one store at t per pass, t += 1, p += 1 or 2), and the OUTER loop at block 4 (4 → 5 → 7 → count →
  16 → 18 → copy → 27 → 29 → 4, with m := p + 1). Exits: block 6 and 17 (`ret -1`), block 30 → 31 and 28 → 31 (the final zero
  store at t, then `ret` of (t + 1) − 0 truncated).

## The design (a fork; the other arm is the named fallback)
- **Arm N (TAKEN): name's region ONLY, Ln ≤ 2⁶⁰**, p1's shape. q0 needs NO region: `srcR_stR` takes none, a q0 probe whose index
  is in range steps by `srcR_ld`, and a store or load past q0's region is a stuck run. t is bounded RELATIONALLY, by the invariant
  the writer's own L2 safety proof already carries (GreenCaresFixedCv d4/d19, with z replaced by Ln): outer `0 ≤ t ≤ m ≤ Ln`,
  copy `m ≤ p ≤ Ln, 0 ≤ t ≤ p + 1`, count `0 ≤ p ≤ Ln` (t, m fixed). A label writes its length byte and at most one byte per byte
  it consumes, and consumes its dot, so t ≤ m holds again at m' = p + 1. Every load from name bounds its index (`srcR_ldR`).
- **Arm Q (fallback, UNMEASURED):** both regions, a NEW generic rule bounding a store's index by its success. It would add Lq ≤ 2⁶⁰
  to the claim and one generic lemma. Taken only under a dated addendum here, never by editing this table.
- **Why N:** the claim is stronger (no q0 hypothesis at all), no generic rule is new, and the invariant is one the safety proof
  already proved over the same term.

## Measured before this pin: a PROBE (attempts/SrcFvProbe.lean, 9ea2a26; bf-440, `saltbuild EXIT=0`, 0 errors)
Eight block lemmas, each a shape no earlier stage 3 stepped: f9R (a `not[cmp]` in the jump state: closed by jR's default `hinr`),
f10R (a state-bool branch), f14R (an unchecked `bin add 64` on a symbolic word, by `srcR_mop`), f16R (`cmp ult 64` on one), f18R
and f25R (q0's probe and a store into q0 with no q0 region), f31R (`ofInt 64` of (t + 1) − 0, `trunc 32`, a store), f32R (the
default). **All eight GREEN at the first build, each on the three axioms**, ~18 s wall for the audit (imports replayed). No
prediction rode on the probe; it is why FR2 below names no new rule.

## The object
- **`Brownfield/S2B/SrcFv.lean`** (namespace `Brownfield.SRCF`, new): `SRF R q0 name k rv ln t m p b15 b31`, `goR`, `goRR`
  (into `CS.dRetC` by stage 0b's `fv_default`) and `jR` over `FV.FatFv`; ONE declaration per block, f0R … f32R, with the loop heads
  as f8B, f19B, f4B; the three loops f8R, f19R, f4R by strong induction, assembled in term mode; then
  **`cares_fixed_cv_srcInRange`**. The probe's eight lemmas are copied in VERBATIM (only the namespace changes).
- **`Brownfield/S2B/SrcTypedFv.lean`**: `fv_srcInRange_typed`, one application of `ST.srcInRange_transfer` with stage 2's
  `fv_frag_eFv'`, `fv_frag_typed` and `fv_lowerT_link`.

## The claim
`cares_fixed_cv_srcInRange (q0 name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
SrcInRange (FV.eFv' q0 name, σ)`, cares_count's hypotheses exactly, q0 free.

## Predictions
| id | prediction |
|---|---|
| FR1 | **The claim is GREEN with exactly `hf` and `hLn`:** no q0 region, no Lq, no cell value, no NoZ, no zero byte, no room. In-range holds on every input, including a q0 with no region (its first probe or store sticks) and a name with no zero byte (the load past Ln sticks). |
| FR2 | **One block per declaration, every test as the map says:** the 6 negated tests split by `inR_not_const`; the 6 data tests and 2 state-bool branches split as constants; the 9 guards DECIDED from 0 ≤ (the offset); the 2 `not[cmp]` jump states closed by jR's default `hinr`; block 14 by `srcR_mop`. No new generic rule; `srcR_mopW` unused. |
| FR3 | **Three loops, three measures, the safety proof's invariants:** f8R by (Ln − p).toNat under 0 ≤ p ≤ Ln; f19R by (Ln − p).toNat under m ≤ p ≤ Ln and 0 ≤ t ≤ p + 1; f4R by (Ln − m).toNat under 0 ≤ t ≤ m ≤ Ln. No other invariant. |
| FR4 | `fv_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma about the writer is added. |
| FR5 | **Budget:** ≤ 3 builds at P2 on committed sources (target `Brownfield.S2B.SrcTypedFv`). SrcFv ≤ 420 lines, SrcTypedFv ≤ 25. A walk over 200,000 heartbeats is CUT, never given a raised limit. Before any fix of a red, its site is READ (the error line and the block's code from the map). |
| FR6 | **0 edits to existing files** (SrcR, SrcRS, SrcRN, SrcRW, the steppers, stages 0a–2, the probe included). Every printed lemma is within `[propext, Classical.choice, Quot.sound]`. |
| FR7 | **The probe's eight lemmas build unchanged inside SrcFv** (a `diff` of each, namespace aside, is empty). |

Build: `./logged-build.sh bf-441 Brownfield.S2B.SrcTypedFv` on committed sources (P2, O111).

## What would show this file wrong
- a block that needs q0's region, Lq, a cell value, NoZ or a zero byte to stay in range (Arm N fails; Arm Q by addendum);
- a measure failing at a hand-off (block 15 → 8, 26 → 19, 29 → 4), or t ≤ m failing at block 29;
- a negated test that has to be DECIDED, or a guard that has to be split; a new generic rule;
- any axiom beyond the three; a raised heartbeat limit; this file edited after SrcFv is committed, except a dated addendum.

## ADDENDUM 1 (2026-12-04 15:11 PST, the 171st head, after drafting and BEFORE any build of SrcFv): two deviations, recorded, the table untouched
- **FR5's line budget FAILS as pinned.** SrcFv as drafted is **466 lines** (> 420). The 420 was typed from an estimate, not
  derived; the file was not compacted to meet it. FR5's build and heartbeat clauses stand, to be judged at the build.
- **The namespace is `Brownfield.SRCE`, not `SRCF`.** The census (tools/open_census.py) run on the two drafted files before any
  build found `REDECLARED Brownfield.SRCF.SRF` against SrcSf.lean:22 (sum_copy's stage 3, row 594): a latent clash, since the two
  modules could never be imported together. The rename is 13 counted replacements in SrcFv and 1 in SrcTypedFv; the census then
  reads 0 findings, and FR7's check (each probe lemma against its copy) still reads 8 of 8 IDENTICAL.
