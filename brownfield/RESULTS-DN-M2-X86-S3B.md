# RESULTS-DN-M2-X86-S3B — STATUS-vir row 874, stage S3b: M2's stage-3 frame, its 28 block lemmas and its two loops (scored against pin e416e322)

Scored 2026-12-07 by the 235th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-M2-X86-S3B (pinned at
e416e322 before bf-1031; ADDENDUM 1 at 5d01b0c1, before bf-1032). **ASSUMED (B1, T's ONE-REGION rule): end and src are offsets
into base's region within its length.**

## Verdict: 6 of 7 HOLD; M3B-2p PART FALSE as worded. `dnM2_srcR` is PROVED: M2's term is in range at stage 3 from block 0
`Brownfield.SRCDNM2.dnM2_srcR` (S2B/SrcDnM2L.lean): block 0's entry is in range at EVERY state, on every store with region map
R, given base's and dest's lookups, Lb, Ld ≤ 2^60 and 0 ≤ src ≤ end ≤ 65,535; `[propext, Classical.choice, Quot.sound]`.
**The outer loop, which has no counter, is closed by the re-price's lexicographic measure at its first build:** `d6L`, strong
induction on `(Ld − dest.addr).toNat · 2^62 + (p + 2^60).toNat`; the pointer path returns with p' = 0 + toIntS (sext j) and
¬ p ≤ j.toInt (d11R's decided compare), the label path with dest.addr' + 1 where dest.addr' ≥ dest.addr (d19L's exit bound).

| id | verdict | evidence |
|---|---|---|
| M3B-1 | **HOLDS** | Fresh regenerations into scratch, `cmp` 0 each: SrcDnM2.lean and logs/mk-dn-m2-s3b.out at the addendum's generator (5d01b0c1); attempts/DnM2S3bArm.lean (`--arm --profile`) at the pin's, run from a `git archive` of e416e322 (its CP1 check passed there too). |
| M3B-2 | **HOLDS** | bf-1031 (the arm, built first): `saltbuild EXIT=1`; 3 errors (`:L:C: error`; `^error:` 0), at **288:12** (unsolved goals: b13's run after its split), 289:31 and 289:42 (omega, the jump's two p-region premises), all inside d13R (277–289). |
| M3B-2p | **PART FALSE** | 27 readings (26 attributed by each lemma's own unused-section-variable warning, d13R's by position). d20R 217,041 and d21R 551,817: both over 180,000 and under the stated caps (333,333; 666,666); every other reading under 180,000 (largest d9R 124,929; d13R's red run 107,652). **FALSE: the clause "so the rule below gives their pinned budgets again"** for d21R: the rule maps 551,817 to 700,000, not 800,000 (the pin stated the window's upper bound and not its lower, 583,334). ADDENDUM 1 applied the rule: BUDGET {20: 400,000, 21: 700,000}, one line of SrcDnM2.lean changed. |
| M3B-3 | **HOLDS** | bf-1032 `Brownfield.S2B.SrcDnM2` at ADDENDUM 1's state: `saltbuild EXIT=0`; 0 errors in both orders, 0 `sorry`, 0 heartbeat messages; 34 axiom lines (sxB, sxBP, sleY, goRD, goRRD, jRD, d0R–d27R), each exactly `[propext, Classical.choice, Quot.sound]`. |
| M3B-4 | **HOLDS** | bf-1033 `Brownfield.S2B.SrcDnM2L`, after bf-1032: `saltbuild EXIT=0`; 0 errors in both orders, 0 `sorry`; 4 axiom lines (sxBP_eq, d19L, d6L, dnM2_srcR), each exactly the three. |
| M3B-5 | **HOLDS** | 3 logs: bf-1031, bf-1032, bf-1033 (the re-price's S3b estimate 2–5). |
| M3B-6 | **HOLDS** | `git diff --name-only --diff-filter=MDR e416e322^..HEAD`: 0 files. |

## What the stage shows
1. **The design held at every point the probe could not test:** every jump's region premise was discharged where the table put
   it (b14 → b15's 0 ≤ p from b14's read; b20 → b19 and b21 → b25's p + 1 ≤ 2^60 and dest.addr + 1 ≤ Ld from the probes), and
   b13's written value `0 + @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n j)` was the
   stepper's term (rfl) and sxBP's atom (omega).
2. **The arm reads sxBP's spelling as load-bearing at b13 only** (the one SXB site), as v1.1.2's b15: the same unsolved goal at
   the run after the split, plus the jump's two omegas, which the written value now routes through the bound.
3. **The measured needs of the copy blocks:** d20R 217,041, d21R 551,817 against v1.1.2's twins d22R 236,184, d23R 605,341 (the
   same code; M2's state has 13 slots to v1.1.2's 16).

## Rule drawn (M3B-2p)
A prediction that a rule will reproduce a pinned value states the whole window of readings the rule maps to that value (both
bounds), computed by the rule's own arithmetic, not only the cap.

## Limits
- Stage 3 only: `SrcInRange` of M2's term from block 0. The top (`ofInt 32 space` then the jump), the typed transfer and
  `dnM2_compile` with its source-range premise discharged are S3d (tools/mk_dn_m2_s3d.py, re-aimed and not yet built).
- The heartbeat readings are the arm's (bf-1031, `Elab.async false`); d13R's is a red run's.
- d0R–d27R are GENERATED; the jump table is T's (CP1); the loops and d11R are hand-written.
