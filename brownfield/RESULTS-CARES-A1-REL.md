# RESULTS — STATUS-vir row 762 stage 3: the relation for the AGENT-WRITTEN fix A1 (pinned ffad64a)

Scored by the 181st vir head on local branch `brownfield-layer`. The order: the pin (ffad64a); the object, the red and both logs
(7886b08).

**For EVERY name, the 1.11.0 writer writes no more bytes than A1's count** (`cares_rel_a1`, no bug clause; the 1.11.0 count's own
`cares_rel` needs `¬ endsEscL`). This is the spec half of DESIGN-CARES-AGENT-FIX's choice: with it, the writer in A1's room is
`cares_p1_value_tight` with nothing but the name's premises, once stage 2 proves the patched term returns `cntA1`.

| id | measured | verdict |
|---|---|---|
| AR1 | Brownfield/GreenCaresRelA1.lean is the dry file byte for byte (`cmp`, rc 0; 110 lines). | **HOLDS** |
| AR2 | bf-660: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file (`Built Brownfield.GreenCaresRelA1 (1.5s)`), the two controls elaborated. Axioms: `relA1_main`, `enc_le_a1`, `cntA1_eq`, `cares_rel_a1` all on **[propext, Quot.sound]**; pinned [propext, Classical.choice, Quot.sound] for the first three (their plain twins' lines). | **PART FALSE** (green as pinned; three axiom lines are a strict SUBSET of the pin) |
| AR3 | bf-661 (audit; line 18's `tlA` restored to the 1.11.0 test): `saltbuild EXIT=1`, **6 errors**: the five pinned lines (:39:38 `ht`, :65:43 `ht'`, :82:2 the `0 < z` bullet, :99:10 and :103:36 the controls) AND one unpinned, **:74:2** (`enc_le_a1`'s `s = [46]` case: `unsolved goals ⊢ 1 ≤ 2 + if lastB [46] = some 46 then 0 else 1`, a TRUE goal that `simp [encW, cntA1L, tlA, lc]` cannot evaluate because `lastB` is not in its set); the four theorems read `sorryAx`. | **FALSIFIED** (as pinned: 5 errors) |
| AR4 | 2 logs (bf-660, bf-661) against the bound 3, at P2. `git diff --name-only --diff-filter=MDR ffad64a^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 2: the object, the red). | **HOLDS** |

**2 of 4 HOLD; AR2 PART FALSE; AR3 FALSIFIED.** The object is green and its claim stands; both misses are in what I predicted
ABOUT it.

## The two misses, and the rule each draws
- **AR2 (axioms):** the plain `rel_main`/`enc_le`/`cares_rel` carry Classical.choice; the adaptation does not. The one difference
  is the removed off-bug hypothesis and its derivation (`hx : lastB … ≠ some 46` from `¬ endsEscW`, through `lab_end`), so that
  derivation is where the plain proofs took Classical.choice (not checked further). RULE: an adaptation that REMOVES a step can
  remove an axiom; pin "a subset of the twin's line" unless the derivation is unchanged.
- **AR3 (the red's count):** I counted the steps whose ARITHMETIC uses A1's byte. Line 74's goal is still true under the mutant
  (1 ≤ 2 + …), but the mutant's `tlA` mentions a new function (`lastB`) that the case's `simp` set does not unfold. RULE: a
  backward mutant that adds a FUNCTION to a definition reds every `simp` that unfolds the definition without that function's
  equations, true goals included: count the unfolding sites, not the false goals (beside a seat card).
- The red's substance holds: every step that uses A1's byte went red when the 1.11.0 test returned, and so did one that only
  unfolds it.
