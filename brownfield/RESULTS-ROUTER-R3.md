# STATUS-vir row 528, piece R3: the router RUN at the witness — results against PREDICTIONS-ROUTER-R3 (dda9910)

*[2026-12-21: the branch `router-concrete`, which holds the Lean file and the logs of this page, is not published. The shas of it that this page cites
are not in the sha map.]*

Written 2026-12-01 by the 122nd vir head. The objects are on the main tree's LOCAL `router-concrete`. Every build ran on box-2
through `vir-jq-run.sh`, which refuses unless the clone's HEAD is the pushed sha. The order:
- the probe (5f9a5a3, k7-046);
- the predictions (brownfield dda9910);
- R3 and its red, committed together before either build (396af91), the red's line declared in the commit;
- the red k7-047, then the library k7-048;
- the logs at 95ebef1. Transport sha256 is EQUAL 3/3.

## The result
`K7.router_x86_run` is **GREEN at the library's first build** (k7-048, `saltbuild EXIT=0`, 0 errors in both orders, on
`[propext, Classical.choice, Quot.sound]`; `bytesR` on `[propext]` alone):

**The L3 router, lowered to x86-64 by the VIR's compiler, runs from the concrete machine state `cpuR σ p 0x400000` on the
concrete layout `layR σ`.** For every store whose one 87-cell region sits below ENV and every finishing source run:
- the final store is R4's post-state;
- AND the machine ends DONE with the result related to it, or at OVF, or at a declared RES exit.

What remains of the router theorem's premises is ONLY its source side (RegionAt, the four S/T bounds, σ.WF, Placed, CellsInR,
the run and its value), plus the window p + 87 ≤ 0x2000000. The window includes p = 0, where every other k7 router result sits.
Every code-side and machine-side premise is discharged by a closed fact or by R1/R2.

## Scores
| id | measured | verdict |
|---|---|---|
| RT1 | The statement keeps hreg, hs0, hs4, ht0, ht4, hw, hpl, hc, hs and hev, and adds ONLY hwin. Discharged: hCdef/hP `rfl`, hC `decide`, hb `rw [bytesR]; decide`, hN `simp only [layR] <;> decide`, hL `layR_ok`, hcanon `hcanonR`, hretc `retcR`, hstub `stubR`, hD `driverCall_r`, hrip `rfl`, hlive `hlive_r`. The conclusion was spliced from RouterProved by k7/tools/splice_router_concl.py, with substitutions C 1, P 3, L 3, s 2. | **HOLDS** |
| RT2 | bytesR = 9042 by `decide` under land11's two options. stubR and retcR by `simp only [layR] <;> decide`. | **HOLDS** |
| RT3 | Besides the four facts (bytesR, stubR, retcR, router_x86_run), exactly three lemmas: canonical_of_lt and asm_at_le, verbatim from brownfield X86Concrete apart from the namespace and a doc line, and hcanonR in hcanon11's form. | **HOLDS** |
| RT4 | **k7-047** (the red, bytesR = 9041): `saltbuild EXIT=1`, **exactly ONE error, at :245**, bytesR's `decide` ("proved that the proposition … is false"). hcanonR and router_x86_run close on the sorried statement. | **HOLDS** |
| RT5 | Axioms as above. **2 builds after the probe** (red, then library green at its first build), each `ticket P1` at the matched sha 396af91. **Lines: R3 inserted 75 (72 without its three `#print axioms` lines) against ≤ 70.** | **HOLDS on axioms and builds; FALSE as written on lines (72–75 > 70)** |

## Row 528 whole (R1 + R2 + R3, after the pin build)
- **The price** (PRICE-ROUTER-CONCRETE, 115th head) was ~200 lines and 7–10 builds, plus the pin build.
- **Measured** (`git show 362b4c2:… | wc -l`, then `git diff --numstat` per piece): R1 138 lines (the 115th head's file, with
  region_toNat, layR_vals and doc lines), R2 98 and R3 75, so **311 lines**, over the price's ~200. Library builds: 3, each green
  at its first build. Reds: 3. Probes: 2, plus one non-verdict (k7-042, a stale tree). Pin build: 1. That is 9 builds after the pin build,
  counting the non-verdict.
- **Predictions:** R1 5/5 HOLD. R2 3/5 HOLD (RW3 FALSE as worded on a simp set; RW4 FALSE on its count, a heartbeat timeout
  re-reported twice). R3 4/5 HOLD (RT5 FALSE on lines).
- **Two probes settled the two unmeasured lines before their predictions:** R2's cell recursion made 87 symbolic writes cheap,
  and R3's #eval named the byte counts. Neither price risk materialised.

## What this does NOT claim
- That the router's source run EXISTS or finishes for a given store: hs is a premise, as in every k7 router result.
- Anything for a store with more than one region, or a region above the window.
- Anything pushed: router-concrete is local until row 523's push question is ruled.

**What would show this file wrong:** a figure that does not re-drive from the logs at router-concrete 95ebef1, or a statement that
differs from the source at 396af91.
