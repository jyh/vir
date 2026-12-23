# DESIGN — an AGENT-WRITTEN fix for musl CVE-2014-3484, smaller than v1.1.2 (STATUS-vir row 861; no Lean)

Written 2026-12-07 by the 230th vir head on local branch `brownfield-layer`. The third of its kind, after DESIGN-CARES-AGENT-FIX (A1)
and DESIGN-SUDO-AGENT-FIX (B1): the square's packet part 1 asks for an agent-written diff, and the musl packet
(packets/PACKETS.md, row 859) carries upstream's. Unlike those two notes, this one's numbers were PREDICTED first:
PREDICTIONS-MUSL-AGENT-FIX (pinned at b31ed6bd, before any native or T run), scored below, **7 of 7 HOLD**.

## The bugs, in v1.1.1's own terms (object-MUSL/dn_expand.c)
- **OVERFLOW:** the room test `j>space` compares each label with `space`, which never shrinks as dest fills, so a name of several
  labels writes past dest.
- **HANG:** `for (;;)` has no bound, so a cycle of compression pointers never stops.
Upstream's v1.1.2 (`b3d9e0b94ea7`, −4 +6 against v1.1.1 under D1) makes three changes: (1) the room test reads the room LEFT,
`j>dend-dest`; (2) the clamp 256 → 254; (3) an iteration counter, `for (i=0; i < end-base; i+=2)` and a final `return -1`.
The census (RESULTS-MUSL-NATIVE) found (2) and (3) change values OFF the bugs too: CLAMP and BOUND.

## The candidates (tools/musl_fix_candidates.py, by exact replacement on v1.1.1; each keeps the 256 clamp)
The room change is one line in every candidate, `space -= j;` after the room test: the room left, as `dend-dest` with
dend = dest + min(space, 256).

| id | the patch | its one-sentence reason | diff |
|---|---|---|---|
| M1 | `space -= j;` + upstream's counter (`int len = -1, i, j;`, the `for`, `return -1;`) | the room shrinks as dest fills, and the walk stops after (end − base)/2 steps | −2 +4 |
| **M2** | `space -= j;` + `if (j >= end-base)` → `if (j >= p-base)` | the room shrinks as dest fills, and a pointer must point before itself | **−1 +2** |
| M3 | `space -= j;` + `*lim = src`, `if (j >= lim-base)`, `p = lim = base+j` | the room shrinks, and each pointer must point before the one followed last | −3 +4 |
| K-room · K-barrier · K-self | one change alone: `space -= j;` · M3's barrier · M2's backward test | CONTROLS, each predicted to leave one bug open | −0 +1 · −3 +3 · −1 +1 |

M2's two changed lines (the unified diff with its context is OUTDIR/M2/dn_expand.diff of any `--predict` run):
```
-			if (j >= end-base) return -1;
+			if (j >= p-base) return -1;
 ...
 			if (j>=end-p || j>space) return -1;
+			space -= j;
```

## Measured (logs/cand861-musl-fix.out: `python3 -I tools/musl_fix_candidates.py --census OUTDIR`)
Population: "dn_census 611 + EXTRA 5 = 616 cases" (dn_census.py's, imported; EXTRA: X1 a label loop `[1,'a',192,0]`, X2 a
pointer-only cycle, X3 two backward pointers, X4 a forward pointer, X5 a pointer back into its own name). Native: clang -O0 +
ASan, dest a block of exactly `space` bytes (dn_native.c). T: tools/llvm2s1.py "sha256/16 2733de6f8015a0d3", the stage-0a
HARDENED mode (cut_planner `cares_whole_j`'s flags + one-region base:end,src, ptr-eq, int-phi, live-load). Every row: "model vs
native: 0 mismatches of 616"; "T intake: ACCEPTED"; "T disagrees with native on 0 of 616".

| row | native outcomes | vs p2 (what a caller sees), by the case's census class |
|---|---|---|
| p1 (v1.1.1) | "ASAN 5, HANG 14, RET-1 574, RET>=0 23" | "AGREE/EQ 591, BOUND/ACCEPTS 1, CLAMP/ACCEPTS 2, HANG/HANG 13, OVERFLOW/FAULT 4, X1/FAULT 1, X2/HANG 1, X3/EQ 1, X4/EQ 1, X5/EQ 1" |
| p2 (v1.1.2) | "RET-1 596, RET>=0 20" | all EQ |
| M1 | "RET-1 594, RET>=0 22" | "AGREE/EQ 591, BOUND/EQ 1, CLAMP/ACCEPTS 2, HANG/EQ 13, OVERFLOW/EQ 4, X1/EQ 1, X2/EQ 1, X3/EQ 1, X4/EQ 1, X5/EQ 1" |
| **M2** | "RET-1 598, RET>=0 18" | "AGREE/EQ 588, AGREE/REFUSES 3, BOUND/EQ 1, CLAMP/ACCEPTS 2, HANG/EQ 13, OVERFLOW/EQ 4, X1/EQ 1, X2/EQ 1, X3/EQ 1, X4/REFUSES 1, X5/EQ 1" |
| M3 | "RET-1 599, RET>=0 17" | as M2 but "X5/REFUSES 1" |
| K-room | "HANG 14, RET-1 579, RET>=0 23" | "HANG/HANG 13", "X2/HANG 1"; OVERFLOW/EQ 4 |
| K-barrier | "ASAN 4, RET-1 595, RET>=0 17" | "OVERFLOW/FAULT 4"; HANG/EQ 13 |
| K-self | "ASAN 5, RET-1 593, RET>=0 18" | "OVERFLOW/FAULT 4", "X1/FAULT 1"; HANG/EQ 13 |

The census can see the room line (logs/cand861-musl-mutant-noroom.out, `--mutant noroom`: every candidate built WITHOUT
`space -= j;`, the model keeping it): "model vs native: 4 mismatches" for M1 and M3, "5" for M2 and K-room, "0" for K-barrier and
K-self, each a native `ASAN:heap-buffer-overflow WRITE DEST+k` where the model gives RET −1.

Model-only checks, added AFTER the census (logs/cand861-musl-model-checks.out, `--model-checks`; no native, no T):
- **B (M2's step bound):** M2 ends within src + 2·min(space, 256) + 1 iterations: "past the step bound 0, ASAN 0, of 616" and
  "of 200000" (random, seed 861, lengths 1..48). Control K-room: "past the step bound 16 … of 616", "1740 … of 200000".
- **W (M2's one change off the bugs):** where v1.1.1 returns, split by whether its walk followed a pointer NOT before itself
  (`FWD`): M2 "back/EQ 578" on the census and "back/EQ 192990" on the random 200,000, with no `back` case that is not EQ;
  M1 "back/REFUSES 5" there (the counter refuses long backward walks, upstream's BOUND), M3 "back/REFUSES 56".

What the numbers say:
- **M1, M2 and M3 each close both bugs on the population**, natively and in T's term: FAULT 0, HANG 0, EQ to v1.1.2 on all 4
  OVERFLOW, all 13 HANG, X1 and X2. Every single change leaves one open: the room alone hangs on every census HANG (all 13 are
  cycles of pointers ONLY, with no label), the backward rules alone write past dest.
- **Against v1.1.2 a caller sees:** M1 only the CLAMP (it keeps 256: a name of 255 or 256 text bytes is accepted, and written
  inside dest, since the room is min(space, 256)); M2 also refuses forward pointers (P074, P298, P506, X4); M3 refuses those and
  X5, a backward pointer that is not below the last one followed.

## The choice: M2
- **Smallest** (the row's rule: the smallest that closes both bugs): one line added, one token changed (`end` → `p`), −1 +2
  against upstream's −4 +6. Its reason is one clause per bug, and the second is the compression scheme's own (RFC 1035 §4.1.4
  describes a pointer as one to a PRIOR occurrence of the name; paraphrased here, the RFC text was not re-read).
- **Why it stops, in one line:** p + 2·room falls on every step that does not return (a pointer moves p back; a label moves p
  forward by j and spends j of the room), so the walk takes at most src + 2·min(space, 256) + 1 steps (check B). Neither change
  alone stops it (K-room, K-self).
- **Its one change off the bugs is a named class, FORWARD:** where v1.1.1 returns having followed only backward pointers, M2
  returns the same value and bytes (check W, 0 exceptions in 193,568). Upstream's fix changes two classes (CLAMP, BOUND) and its
  counter refuses some backward walks (M1's "back/REFUSES 5"). So M2's packet part 5 can read *M2 equals v1.1.1 wherever v1.1.1
  is safe and follows only backward pointers*, with no clamp or bound clause. **[CORRECTED by row 865, RESULTS-MUSL-M2-VERSIONS:
  as a theorem this sentence is false without a clamp clause. Where space > 256 and v1.1.1 safely writes a name of 257..space
  bytes, M2 refuses it (`c_outside`). The proved form, `dn_versions_m2`: wherever v1.1.1 follows only backward pointers AND every
  label it copies fits min(space, 256). Check W counted no such case (its zero), so it could not show the clause.]**
- **Kept as the alternative: M1**, if the packet must equal upstream wherever it can: it differs from v1.1.2 only by the clamp,
  and its proof is a port of v1.1.2's (see the route). M3 is larger than M2 and stricter with no safety gain here.

## The predictions, scored (PREDICTIONS-MUSL-AGENT-FIX, pinned at b31ed6bd)
| id | verdict | the reading |
|---|---|---|
| F1 | HOLD | "model vs native: 0 mismatches of 616" for all 8 rows; every native count equals its pinned model count. |
| F2 | HOLD | M1, M2, M3: no ASAN, no HANG; EQ to p2 on OVERFLOW 4, HANG 13, BOUND 1, X1–X3. |
| F3 | HOLD | vs p2: M1 only "CLAMP/ACCEPTS 2"; M2 + "AGREE/REFUSES 3", "X4/REFUSES 1"; M3 + "X5/REFUSES 1". |
| F4 | HOLD | K-room "HANG 14", K-barrier "ASAN 4", K-self "ASAN 5", each the other bug closed. |
| F5 | HOLD | all six "T intake: ACCEPTED"; "T disagrees with native on 0 of 616" for all 8 rows. |
| F6 | HOLD | noroom mismatches 4 / 5 / 4 / 5 / 0 / 0, each native ASAN WRITE DEST against model RET −1. |
| F7 | HOLD | M2, −1 +2, is the smallest candidate with FAULT 0 and HANG 0. |

## The route for M2 (PRICED; predictions first, P1)
1. **The object** (0 logs): object-MUSL/dn_expand_m2.c by a script applying the tool's M2 patch (as mk_cares_a1), its .O0.ll by
   CMD.txt's recipe, T in its 16 modes, TL_dn_expand_m2_mcvj with row 838's hardened flags; the agent diff against blob
   96adf37e (packets/musl-CVE-2014-3484-agentM2.diff); hunk_locs' pair.
2. **The spec and its ONE new proof** (2–5 logs): tools/dn_spec.py gains an M2 mode, `walkM2` = DnSpec1's `walk1` with the room
   left and the pointer bound p, its examples read against native on the 616 cases; then `walkM2_ends`, term-free: walkM2 at fuel
   src + 2·cap + 1 always returns, by the measure p + 2·room (check B is its census).
3. **The term** (3–6 logs): a port of v1.1.1's TOTAL proof (GreenDn1H 473 lines + GreenDn1H2 258, row 860 P5c), whose two
   hypotheses become theorems for M2: ENDS (`dnSpec1 … n = some r`) by `walkM2_ends`, COPY (`dnFitsS1`) by the room, as in
   v1.1.2. Read tools/block_armdiff.py on v1.1.1's term against M2's first: the pointer test and the label block's store differ.
4. **The versions** (1–3 logs): M2 against v1.1.1 on check W's domain (v1.1.1 returns, every pointer backward), one post; closed
   examples at D1 (T1) and D3 (T2) where v1.1.1 faults and hangs and M2 returns −1.
Total 6–14 logs. **M1's route, for comparison:** v1.1.2's chain (GreenDnJ–GreenDnJ4 and the H twins, rows 843–862) ported with
the clamp at 256 and the room as an Int slot rather than `dend`; its counter needs no new termination proof. Not priced in logs
until block_armdiff reads M1's term against v1.1.2's.

## Limits
- The census population only (611 + 5; lengths 1..12 over a 10-byte palette); checks B and W are the MODEL's (no native, no T)
  over a wider random population, and none of it is a theorem: that is the route's.
- B1 is assumed as everywhere in musl's chain (end and src are offsets into base's region within its length); space ≥ 0 (the
  native driver's).
- The candidates are this head's; "smallest" is the smallest of three that close both bugs, plus the argument that M2 adds one
  line and changes one token.
- M2 refuses messages that rely on forward pointers, which v1.1.1 (and v1.1.2, within its counter) accept: P074, P298, P506, X4
  here, 330 of the random 200,000. RFC 1035 does not produce them; whether any real encoder does was not measured.
