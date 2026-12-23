# PREDICTIONS — STATUS-vir row 771 stage 2b: A1's CLOSED x86 witnesses and MAIN sides

Pinned 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`, BEFORE the objects exist and before their build.
Stage 2a (RESULTS-CARES-A1-X86J-2, 5/5) proved `cares_count_a1_x86j_value` (A1's hardened count through x86 by G) and
`cares_versions_a1_x86j` (A1 and 1.12.0 at x86, every name). This stage grounds both at a concrete name, as row 735 4b/4c did for
1.11.0's count and row 739 V2/V3 for 1.11.0's version theorem: a closed witness (no hypothesis) and its main side (no resource
disjunct).

## Measured before the pin (not predictions)
- **The concrete sizes, re-derived by measurement** (attempts/X86MainKA1jProbe.lean, committed with this pin): bf-685 EXIT=1 (my
  probe's slip: one `#eval`'s open line did not reach `base0`; its other five lines printed), then bf-686 EXIT=0 with that one line
  qualified. Each A1 value beside the CONTROL, 1.11.0's hardened count, which reproduces its recorded figures:

  | at the name "a" (X86WitZv's p0Z, fnZ, σZ, layZ) | A1 (`eTyKA1j`) | 1.11.0 hardened (`eTyKj`) |
  |---|---|---|
  | run₂'s first return step; the returned atom evaluates | 90, yes | 111, yes |
  | buffer needs (main, table) against layZ.bufN = 64 | (7, [10]) | (7, [10]) |
  | code bytes | 51,040 | 59,230 |
  | stub head bytes; layZ.stubRet − base0 | 35; 35 | 35; 35 |
  | least no-RES walk fuel at layZ (`okRun`) | 101 | 124 |
  | word-run stop index from G's start state | 100 | 123 (row 735's HN2) |
  | the count's value (`cntA1`, `cntK`) | 3 | 3 |

  So every bound the template files carry stays a bound for A1 (run₂ fuel 1000, walk fuel 1000, `< 2 ^ 40`), A1's needs and stub
  head fit X86WitZv's layout unchanged, and A1's room at "a" equals 1.11.0's (3 = LQ). A1's run is 23 word steps shorter: block 8
  (the last byte's '.' load and test), which A1 dropped.
- **The derivation** (tools/mk_cares_a1_x86j_s5.py, committed with this pin): X86WitKA1j and X86MainKA1j are token-rule twins of
  X86WitKj and X86MainKj (stage 1's rules loaded by path, plus `hKZk` → `hKA1Zk` and the count's x86j names; renames `cntK` 4,
  `hKZk` 4, `cares_count_x86j_value` 3, `…_runK` 3, `…_closedK` 5, `…_mainK` 4; substrings `Kj` 98, `kj` 16); X86MainKA1j's
  comparison `#eval` is re-aimed from the PLAIN 1.11.0 count to the HARDENED one. X86WitEA1j and X86MainEA1j are DELTAS that IMPORT
  X86WitEj and X86MainEj (A1 changes only the count): X86WitEA1j adds `roomKA1` and the `example`/`closedV` blocks as row 739's
  generator derives them (called, not re-typed; CONTROL: filled with row 739's 101 arguments, all three blocks occur in
  X86WitEj.lean byte for byte), filled with the 100 arguments parsed from `cares_versions_a1_x86j`'s own binders (row 739's tables,
  `hoff` gone, `hK` at hKA1Zk, conjunct 1 at X86WitKA1j's code facts and run, conjunct 2's room at roomKA1 three times);
  X86MainEA1j adds `s0WA1j`, `okWA1j` (the 1.11.0 writer in A1's room) and mainV, reusing okKA1j, okZj, okEj.
- tools/open_census.py over the four dry objects: 0 findings.
- **The headline instrument at ca36cee** (tools/mk_headlines_x86j.py into scratch; harness/headline_apps.py from the main checkout,
  selftest 25 arms 0 failed): 23 hardened x86 theorems, 19 GROUNDED, **4 UNGROUNDED**: A1's two (this stage) and B1's two,
  `unesc_b1_x86j_value` and `unesc_versions_b1_x86j` (row 770 built no closed witness for B1; its template p1 chain has one,
  X86WitUnj: a new queue row, not this pin).

## The objects (this pin)
Brownfield/S2B/X86WitKA1j.lean, X86MainKA1j.lean, X86WitEA1j.lean, X86MainEA1j.lean by
`python3 -I tools/mk_cares_a1_x86j_s5.py --objects`; the reds by `--mutants` into attempts/, committed before their builds.

## Predictions
| id | prediction |
|---|---|
| Q1 | The four committed objects are the dry files byte for byte (`cmp`). |
| Q2 | GREEN at the FIRST build (ONE `saltbuild`, targets `Brownfield.S2B.X86MainKA1j` and `Brownfield.S2B.X86MainEA1j`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the nine `#print axioms` lines of the four files (hKA1Zk, …_runK, …_closedK, okKA1j, …_mainK, roomKA1, …_closedV, okWA1j, …_mainV) each within [propext, Classical.choice, Quot.sound]. Warnings are not predicted. |
| Q3 | The `#check` types, each counted in its own block of the log: `cares_count_a1_x86j_closedK` and `cares_versions_a1_x86j_closedV` with no hypothesis before the conclusion; `cares_count_a1_x86j_mainK` 0 `∨`, 0 `ResWhy`; `cares_versions_a1_x86j_mainV` 4 × `∃ mm`, 4 × `S3.R3`, 4 × `done ws`, 4 × `VRel`, 0 `∨`, 0 `ResWhy`. |
| Q4 | The `#eval`s: X86MainKA1j prints `some 100` then `some 123` (REPRODUCTIONS of bf-686 in another module, by another start-state definition; not predictions); X86MainEA1j prints **`some 647`** (a PREDICTION: A1's room at "a" is 3, 1.11.0's too, so the writer's start state is the value of X86MainEj's s0Wj, whose stop row 739 V3 read at 647). |
| Q5 | The headline instrument at the objects' commit: the list regenerated by `tools/mk_headlines_x86j.py <sha> --write` has the same 23 names (the new files declare no `x86j` theorem); `harness/headline_apps.py --sha <sha> --list brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv` reads **GROUNDED 21, UNGROUNDED 2** (exactly `unesc_b1_x86j_value` and `unesc_versions_b1_x86j`), OPEN 0, GROUNDED-UNLOGGED 0: A1's two move to GROUNDED and nothing else moves. |
| Q6 | **R1** (attempts/X86WitKA1jMutB.lean, audit; `hKA1Zk`'s bound `2 ^ 31` → `3`, false since cntA1 at "a" is 3): `saltbuild EXIT=1`, **EXACTLY 3 errors**, at **:18:43** (`decide` proved the proposition false), **:58:92** and **:90:71** (Application type mismatch at the argument `hKA1Zk`, in `…_runK` and the `example`): row 735 HV3's shape at A1's names. |
| Q7 | **R2** (attempts/X86MainKA1jMutF.lean, audit; okKA1j's fuel 1000 → 100, one below bf-686's least no-RES fuel 101): `saltbuild EXIT=1`, **ONE error, at :19:81** (`decide` proved the proposition false). The kernel's walk agrees with the measured boundary. |
| Q8 | **R3** (attempts/X86MainEA1jMutF.lean, audit; okWA1j's fuel 2000 → 647): `saltbuild EXIT=1`, **ONE error, at :24:77** (`decide` proved the proposition false). Derived, not measured: the writer stops at 647 (Q4) and the least fuel is the stop + 1 (bf-686: 100/101, 123/124). |
| Q9 | Budget: this stage ≤ 6 logs at P2 (bf-685 and bf-686 before the pin, the objects' one build, the three reds). No file that existed before this pin is modified except brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv, regenerated as Q5 pins: `git diff --name-only --diff-filter=MDR <pin>^..HEAD` from the toplevel lists exactly that file (with `A` added, the control lists the new files). |

## What would show this file wrong
an error at the first build; a `#print axioms` line outside the three; a resource disjunct (`∨`, `ResWhy`) in either main side; a
writer stop other than 647; any headline other than A1's two changing state, or either of A1's two not GROUNDED; a red at another
site, more than predicted, or not at all; this file edited after the objects exist, except a dated addendum.

**LATER (2026-12-06, the 193rd head; desk ADZ):** the UNGROUNDED readings above are superseded. At df01d820 the harness reads A1's two and B1's two (`unesc_b1_x86j_value`, `unesc_versions_b1_x86j`) GROUNDED, and all 31 hardened x86 headlines GROUNDED (logs/headline-apps-810-df01d820.out, RESULTS-OUT-GROUND).
