# STATUS-vir row 709 step 5: the fix packet's ITEM 5 for c-ares CVE-2016-5180 at L2 — PRICE and PREDICTIONS, pinned BEFORE any Lean

Written 2026-12-04 by the 166th vir head on local branch `brownfield-layer`, after step 4 (RESULTS-CARES-VALUE-2, 58773b9:
`cares_fixed_value` proved for p2's writer). Template: PREDICTIONS-SUDO-ITEM5-LEAN (row 704, sudo's item 5 at L2).
**When this file is committed:** no Lean of this step exists. tools/cares_labs_check.py exists and has run once (below).

## The object
- p1's writer: T's `--movechk` term of object-CARES/cares_encode.O0.ll (1.11.0, `int len`), `Brownfield/TL_cares_encode_mc.lean`,
  generated in row 708. Not regenerated, not edited.
- p2's writer: `TL_cares_encode_fixed_mc` (1.12.0, `size_t len`) and its value `Brownfield.CS.cares_fixed_value` (bf-374).
  Imported, not edited.
- **The two terms differ at exactly six sites, all in `len`'s width** (the terms split at each `.ite`/`.letOp` into 148 lines
  each, with the term name unified; `diff` prints 6 changed lines): len's initial value (the entry; both arms of block 0's
  branch, to blocks 1 and 3, on one line; block 7, `len = 0`) is `bits .w32` against `bits .w64`; block 14's `len++` is `chk addNsw .w32`
  against `bin add .w64`; block 16's `len > 63` is `cmp slt .w32` against `cmp ult .w64`; block 18's length byte is
  `trunc p8_32` against `trunc p8_64`. Every other block is byte-identical.

## PRICE: p1's writer value by port, or a relation between the two terms
- **(A) Port CV1/CV2 to p1's term (CHOSEN).** The proofs read len at three blocks (14, 16, 18) and carry its width in the state
  and in each lemma's `ln` parameter. A generator (tools/mk_cares_p1.py) copies GreenCaresSafe's skeleton (the chain, the
  default, the state, goC/goRC/jC, the entry), GreenCaresV1 and GreenCaresV2 with renames, the width change, the three op sites
  and the domain clause, each replacement counted. Estimate: about 650–750 generated lines with at most 80 new, 1 probe plus
  3–5 proof builds plus 2 reds.
- **(B) Relate the two terms (NOT CHOSEN).** It needs a RELATIONAL program logic over two `Tm₂` runs (a product of the two
  dispatchers, the fix/chain unfolding on both sides, a relation on states that maps `bits .w32` len to `bits .w64` len).
  Nothing in Brownfield states one: every claim here is a unary `Triple`. It would be new library work with no prior measure,
  and item 5 needs only the two values.

## The design (pinned here)
- **The domain clause `labsLt (B : Nat) (s : List Nat) : Prop`**, by encW's recursion (well-founded on length):
  `labsLt B [] = True`; `labsLt B (46 :: r) = True`; otherwise, with (l, R) = lab s,
  `|l| < B ∧ (63 < |l| ∨ labsLt B (R.drop 1))`.
  Every label the writer's scan REACHES counts under B bytes, escapes applied. A label over 63 is counted whole (len reaches its
  count) and then returns -1, so no later label is reached. **B = 2^31**: `len++` at len = INT_MAX = 2^31 − 1 is T's `chk
  addNsw .w32` failing, so p1's writer overflows exactly when a reached label counts 2^31 or more.
- **The claims** (s = `bsR name fn z 0`, P = `RegionAt name Ln fn ∗ RegionAt q0 Lq fq`,
  Q = `PostV name q0 Ln Lq fn (bv32 (retC (enc s))) (put q0 (enc s).1 fq)`, the step-4 post unchanged):
  - **`Brownfield.CP.cares_p1_value`**: hz0, hzL, hzero, NoZ, **`labsLt (2 ^ 31) s`**, hroom (z + 2 ≤ Lq) ⊢
    `Triple P (eCares q0 name) Q`. p1 does NOT need z < 2^64: its len is bounded by the clause.
  - **`Brownfield.CP.cares_item5`, ITEM 5**: hz0, hzL, hzero, NoZ, z < 2^64, labsLt (2^31) s, hroom ⊢
    `Triple P (eCares q0 name) Q ∧ Triple P (CS.eCaresFixed q0 name) Q`: on the domain, p1's writer and p2's writer satisfy the
    SAME value triple from the same precondition.

## Design check, run BEFORE this pin (no Lean): tools/cares_labs_check.py, output committed beside it
p1's writer model (cares_xm_native.model's text with ONE change: `len++` faults at len = B − 1) against `labsLt B`, transcribed,
at scaled bounds B ∈ {1..7, 63, 64, 65, 66, 70, 71}, in p2's room (strlen + 2), on 5,479 names (cares_native's 5,471 plus 8
long-label names that reach the 63 disjunct): **0 disagreements at every B**; **0 non-overflow faults** (p1's writer never faults
in p2's room, the 191 bug names included); mutant M1 (`|l| ≤ B`) disagrees on 4,112 (name, B) pairs, mutant M2 (the 63
disjunct dropped) on 3. VERDICT EXACT.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| IT1 | `cares_p1_value` closes on exactly the six hypotheses above (no z < 2^64). Axioms `[propext, Classical.choice, Quot.sound]`. | the bf log | another hypothesis, or an axiom beyond the three | blind |
| IT2 | **`cares_item5` closes as `⟨cares_p1_value …, CS.cares_fixed_value …⟩`, no other lemma, on exactly the seven hypotheses above. It carries NO bug clause:** the two writers agree on the 191 bug names too, because the bug is p1's COUNT's room (step 3), not its writer. Standard axioms. | the source, the log | another lemma or hypothesis, an axiom | blind |
| IT3 | **The port is mechanical except at named sites.** `mk_cares_p1.py --check` reproduces every generated file byte for byte from the three CS sources and T's entry (rc 0). Its replacements are exactly: renames (term, namespace, entry, claim); len's width (the state, every `ln` parameter, `bv` → `bv32`); block 14 (one manual `mopR` step for `chk addNsw`); block 16 (rd63's signed 32-bit twin); block 18 (lenbyte's 32-bit twin); the domain (hz64 → labsLt at o4V and v0V; c8V gains `C < 2^31`). **NEW lemmas: at most four** (the add step, the signed test, the length byte, and one for labsLt), plus labsLt itself. | the generator's source and --check | a replacement outside these classes, or a fifth new lemma | blind |
| IT4 | **The bound 2^31 is read at exactly TWO sites: block 14's fit (`c + 1 < 2^31`) and block 16's signed read (`C < 2^31`). B = 2^31, not 2^31 − 1:** a label that counts exactly 2^31 − 1 bytes is IN the domain. So ERRATUM E1's sentence "on a label of 2^31 − 1 bytes or more, 1.11.0's `len++` overflows" is **FALSE at exactly 2^31 − 1** (off by one). After the green, an addendum E1a beside the object says so, and the old sentence is censused across the tree, the seat and the bus (desk ADZ). | the source; the log | the proof needs a third site, or B = 2^31 does not close | blind |
| IT5 | **A goal-state PROBE first** (attempts/CaresP1Probe.lean, an audit build counted below): blocks 14, 16 and 18 of p1's term, so the three op sites are written from T's own forms. Then **the first proof build of each file is GREEN or fails only at a NAMED risk site:** block 14's mop step, rd63's signed twin, lenbyte's twin, labsLt's unfolding in o4V, heartbeats in o4V. | the logs | an error at an unnamed site | blind |
| IT6 | **Two reds, pinned to their lines after the green and before their runs** (attempts/CARES-ITEM5-REDS.md): R1 the bound (c8V's `C < 2^31` loosened to `C < 2^31 + 1`; it must stop at block 14's fit); R2 the spec (cares_p1_value's return read as `retC (encW s)`, D4 dropped; it must stop at the claim's last step and at cares_item5, which needs p2's post). | the reds' logs | a red elsewhere than pinned | blind |
| IT7 | **≤ 7 builds** (1 probe + ≤ 4 proof + 2 reds), each `PRIO=P2 ./logged-build.sh bf-NNN` on committed sources, numbered from bf-377. **Lines: ≤ 760 generated** (GreenCaresP1 + P1V1 + P1V2) **+ ≤ 60 in GreenCaresItem5.lean.** | the logs; `wc -l` | more | blind |
| IT8 | **0 library lines:** `git diff` over GreenCares{Safe,V1,V2}.lean, TL_*, Stepper*, GreenUnesc* is empty from this pin to the RESULTS commit. | git | a line | blind |

## The measured counterpart (cited, not re-run)
Step 1 of this row (be68451) compared p2's writer term with p1's on all 87,536 census runs in T's interpreter (8 layer modes,
5,471 names, rooms strlen + 2 and strlen + 1): equal. CN4 (RESULTS-CARES-NATIVE): off the bug, p1 and p2 (each version's own
room) return the same value and write the same bytes on all three axes. Neither axis reaches a label of 2^31 bytes.

## Limits, stated before the run
- **This item 5 is about the WRITERS at one room (z + 2, p2's sizing).** It does not run p1's COUNT (TL_cares_count_mc). The
  version-level item 5, "off the bug, each version in its OWN room gives the same result", needs two more facts: p1's count's
  VALUE (|(enc s).1| off endsEsc, one less on it) and the writer's value in a TIGHT room (|(enc s).1| ≤ z + 2). That is step 6,
  priced after this one.
- Partial correctness, as every Triple here: no run faults, and a run that finishes meets the post.
- T is trusted. The theorems are about the two generated terms as printed.

## What would show this file wrong
A row edited after this step's Lean is committed; a verdict not read from a `saltbuild EXIT=` line and its errors counted in both
orders; a red whose mutant is not its one-line diff.
