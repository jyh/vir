# RESULTS — STATUS-vir row 725: a closed witness of `cares_size_x86_value` (PREDICTIONS-CARES-SIZE-X86-WIT, pinned 8229b73)

Scored by the 172nd vir head on local branch `brownfield-layer`. The order: the pin (8229b73, 15:57:21); X86WitZv and the red
written and committed before any build, with ADDENDUM 1 fixing the red's site (1580c60, 16:04:53); bf-457 (red, unplanned); the
fix, the red regenerated, ADDENDUM 2 moving the red's site, committed before the next build (3c5b03b, 16:06:21); bf-458; bf-459.

**A brownfield x86 theorem is GROUNDED for the first time.** `S2BX.cares_size_x86_value` (c-ares 1.12.0's size function through
x86) has a closed witness: every premise is discharged by a closed term at the name "a" placed at p0 = 0x0C000000, including the
ones no earlier witness had met for a capability-taking instance: a layout whose live cells are the store's own region (`layZ`,
all 18 `Lay3.Ok` fields), a CPU holding that region and the two argument words (`driverCall_z`), and `hlive`. The finishing
source run is `run₂` evaluated, so `cares_size_x86_closedZ` has no hypothesis left. Through it, G itself
(`S3.B.G.compile_x86_noovf`) also reads GROUNDED: its premises are jointly satisfiable at an instance with a capability.

| id | measured | verdict |
|---|---|---|
| WZ1 | bf-458: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `layZ_ok`, `driverCall_z`, `cares_size_x86_runZ` and `cares_size_x86_closedZ` each depend on [propext, Classical.choice, Quot.sound] (the last two use every W1–W4 declaration). | **HOLDS** (green at the SECOND build; see bf-457) |
| WZ2 | `#check @cares_size_x86_runZ`: `∀ a σ' w, Steps₂ (instL 0 [.const (.cap p0Z)] eTyZ, σZ ⊎ Store.empty) (.ret a, σ') → a.eval = some w → ∃ mm, …`: the two hypotheses, no x86 premise. | **HOLDS** |
| WZ3 | `#check @cares_size_x86_closedZ`: `∃ mm, …` with NO hypothesis; its value `bits 64 (1 + 2)`, z + 2. `harness/headline_apps.py --sha a414a5f`: `cares_size_x86_value` **GROUNDED** (and `compile_x86_noovf`); UNGROUNDED 32 → 30 (logs/ground-brownfield-x86-a414a5f.out). | **HOLDS** |
| WZ4 | bf-459 (audit): `saltbuild EXIT=1`, **ONE error, at :240:74** (`decide` proved the length word's readback false), the site ADDENDUM 2 fixed before the build; plain `grep -c error` reads 1. ADDENDUM 1's :239:14 was voided by bf-457's fix, which added a line above it. | **HOLDS** (at the re-pinned site) |
| WZ5 | 3 logs (bf-457, 458, 459) against the price's 8–10 and the bound 10; P2; `git diff --name-only --diff-filter=MDR 8229b73..HEAD -- '*.lean' tools/` lists 0 files. | **HOLDS** |

**5 of 5 HOLD.**

## The unplanned red, bf-457 (`saltbuild EXIT=1`, 6 errors), and what it was not
None of the six touched the witness's content: `interval_cases` is not in this closure's imports (one unknown tactic and its
unsolved goal); `decide` refuses a goal with a free variable, which three shapes had: the two `words` arms (the list index carries
its bound's proof) and `1 ≤ ilen15 x` twice. Fixed by a `match`, `simp only [List.getElem_cons_*]` before `decide`, and row 526's
ascription `(by decide : 1 ≤ 15)`. Everything else elaborated at the first build, the code facts by `decide` and the `run₂`
evaluation by `rfl` included (the file builds in 1.8 s).

## What it says, and what it does not
- `cares_size_x86_value` is NOT VACUOUS: its premises hold together for a real program and input. The theorem's conclusion is a
  disjunction (DONE with the related value z + 2, or the resource exit); the witness does not say which one the machine takes.
  That needs `runP` evaluated, which is not done here.
- One function at one input. The other 29 x86 theorems are still UNGROUNDED, among them `cares_versions_x86` and the three other
  c-ares theorems; each writer needs a second region (the output) in the store and the layout's live set.
- The layout is a choice (row 521's addresses, env0 two words below envTop, a 64-word buffer); `live` is set to the store's live
  cells, which makes `hlive` the identity and `live_sep` the general `sep_of_layout`. A layout with more live cells than the store
  would need its own Sep proof.
- Two linter warnings: `cares_size_x86_runZ` and `cares_size_x86_closedZ` are `def`s of propositions (their types are inferred, not
  retyped); not errors.

## Slips (each caught before it cost anything)
- The red's first site was pinned before the first build; the fix moved it, so it was re-pinned (ADDENDUM 2) before the red ran.
- **bf-457's log was staged with a home path in its trace line** (a failed build prints LEAN_PATH): I printed the count, then
  staged it anyway. The pre-commit hook refused the commit; the log was redacted in the established form and committed with the
  gate inside the command. This is the slip a seat card names.
