# RESULTS-DN-S3 — STATUS-vir row 845, S3: musl v1.1.2's OUTER WALK over its hardened term (against pin 4f00572a)

Written 2026-12-06 by the 211th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-DN-S3 (pin 4f00572a, its
ADDENDUM pinned at 9854eebc before the red build). Logs bf-955 … bf-959 (5).

**B1's ASSUMED contract binds every result:** `end` and `src` are offsets into base's region, 0 ≤ src ≤ end ≤ its length.

## What is proved
**`walk7`** (Brownfield/GreenDnJ3.lean, hand-written, 550 lines by `wc -l`): at T's block 7 (`for.cond`) with the counter i, the
fuel n = (en − i + 1) / 2, the read offset p (0 ≤ p < en), dest holding `out` from its base (dest.addr = |out| ≤ cap, dend =
cap), len = ln (−1 ≤ ln ≤ en + 1, and ln < 0 only while src ≤ p), and dest's contents `dnPut dest out gd`, the term ends in
PostDn for o = `DNS.walk (msgOf base fb en) en src cap n p out ln`, the spec's walk (S1a). Its hypotheses: `Bytes base Lb fb`,
en ≤ Lb, MsgLen (en ≤ 65,535), 0 ≤ src, cap ≤ Ld, and **cap ≤ 254** (the spec's clamp; see SP6). It is CPS-free: every exit
(b10, b14, b19, b30 with −1; b26 with the length) reaches block 31 by GreenDnJ's `d31`, and the label branch runs S2's `d21`.

The block lemmas `d7`–`d30` are in CPS, one declaration each, each stepped by `vrunVJ` to its test; `ite_cases` splits the
test and a read-back lemma gives the Int fact. Hand steps: the two checked adds (b17 `zext b + 1` by `addNswZ1`, b29 `i + 2`
by `addNsw2`) and b15's `sext`/`toIntS` (as GreenDnJ's d3). No stepper rule was added.

| receipt | value |
|---|---|
| green build | bf-958: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 home paths; GreenDnJ3 built in 4.1 s |
| axioms | 21 of 21 `#print axioms` lines: 15 `[propext, Classical.choice, Quot.sound]`, 6 `[propext, Quot.sound]` |
| red build | bf-959: `saltbuild EXIT=1`, exactly 3 errors at attempts/GreenDnJ3Red.lean:24, :40, :131, each `omega could not prove the goal`; no abort |
| open_census | 0 findings over GreenDnJ3 (46 declarations) and the red file (3) |

## Scoring (7 of 8 HOLD)
| id | verdict | evidence |
|---|---|---|
| SP1 | HOLDS | bf-955: EXIT=0, 0 errors both orders, 13 `declaration uses \`sorry\`` warnings (lines 19 … 108, one per example). |
| SP2 | HOLDS | The probe's goals (bf-955): `vrunVJ` stopped at the `ite` in b7, b8, b9, b11, b13, b15, b16, b18, b24; at `chk addNsw` in b17 and b29; at the JUMP in b12 and b25; b11's `chk shl` was stepped (its jump carries `… <<< (8#Width.w32.n).toNat`). |
| SP3 | HOLDS | `git diff --name-status --diff-filter=MDR 4f00572a^..HEAD -- brownfield/` lists nothing. |
| SP4 | HOLDS | Green at bf-958, the third build after the probe (bf-956 EXIT=1 with 10 errors; bf-957 EXIT=1 with 1). |
| SP5 | HOLDS | GreenDnJ3 has 0 `set_option` lines; b11 is one declaration (`d11`). |
| SP6 | **FALSE** | walk7 carries one hypothesis beyond the pinned list: cap ≤ 254. Block 18 reads `dend − dest` through `ofInt 64` and a signed compare, and nothing else in the walk bounds cap above. Found while writing, before the file's first build, and stated in that commit (577071a6). S4 discharges it from the spec's clamp. |
| SP7 | HOLDS | The red file regenerates byte-identical (`cmp` 0, before and after the pin of its sites); bf-959's three errors are at the pinned lines 24, 40, 131. |
| SP8 | HOLDS | 5 logs (bf-955 … bf-959), within 6 and within the price's 4–10. |

## What the builds found (bf-956, bf-957)
- **`msgOf`'s list is Mathlib's monad coercion.** `(List.range n).map (fun k => fb (base + k))` with k an Int coerces the range
  through the List monad (`flatMap` of singletons), so `List.getElem?_range` does not match it. `msgOf_eq` restates it as one
  plain map (by `show` with the binder typed `Nat`, then `← List.map_eq_flatMap` and `List.map_map`). A first `show` with an
  untyped binder elaborated by coercing the list again (bf-957's one error).
- `Nat.cast_ofNat` is not a constant in this environment; `omega` reads the literal casts without it.
- `decide` could not synthesize `Decidable (4294967295#Width.w32.n = BitVec.ofInt 32 (-1))` inside a jump's argument (four
  exits); the same equation as a standalone lemma (`m1_eq`) is decided.
- d17's read-back of `ofInt 64 (end − p)` needs p ≤ end (an i64 range for end − p); d17 now takes it.
- bf-956's ten errors were all in helpers and exit blocks: walk7's own proof elaborated at the first build (its axioms then
  read `sorryAx` only through the failed helpers).

## LIMITS
- The walk starts at block 7. Blocks 0–6 (the entry, the clamp, `p == end || !*p`, i := 0) and DnClaim itself are S4's.
- `cap ≤ 254` and `cap ≤ Ld` are premises here; S4 must supply both from SpaceOK and the clamp.
- Each read-back is an equality between the stepper's Boolean and a `decide` of the Int fact, used by `Eq.trans` against
  the stepped form (definitional unfolding of `Cmp.ap`, `Bin.ap` and the widths); a change in the stepper's output form
  would break the application, not silently weaken it.

## Slips (disclosed)
- An edit script was written by a heredoc to `cat` (not an interpreter) before being run as a file; Write is the form.
- bf-956/957's logs (failed builds: a LEAN_PATH trace with home paths) were staged without a count; the local pre-commit hook
  REFUSED the commit (2 lines), the red build chained after it did not run, and both logs were redacted before the commit
  that holds them (9854eebc).
- The first count of the probe's `sorry` warnings used a straight-quote needle and read 0; the log's form uses backticks
  (13). A needle defect, caught before scoring.
