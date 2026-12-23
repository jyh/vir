# RESULTS — STATUS-vir row 735 stage 4c, and row 735 WHOLE: the hardened count on its MAIN side (pinned f6102a8)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its generator (f6102a8); X86MainKj generated,
committed before its build (a3420f4); bf-504 (green); ADDENDUM 1 and the red (ecf84fd); bf-505 (the red).

**At the name "a", the hardened compiled count returns 3 as a word**: `cares_count_x86j_mainK` (no hypothesis, no resource disjunct;
its type inferred from the closed witness). The word run stops at step **123**, against the PLAIN count's **108** from the same start
state, printed in the same file: 15 more word steps for the five poison statements the run executes, 3 each, as the size function's
measured 6 for two predicted.

| id | measured | verdict |
|---|---|---|
| HN1 | X86MainKj byte-equal to the dry run (`cmp` 0); bf-504, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `#check` prints `∃ mm ws m', S3.R3 … (VIRC.WSt.done ws, m') … ∧ …`, 0 `∨` and 0 `ResWhy` over the printed type; `okKj` and `cares_count_x86j_mainK` on the three axioms. | **HOLDS** |
| HN2 | bf-504's two `#eval`s: hardened `some 123` (:28), plain `some 108` (:32); **123 − 108 = 15**, exactly as pinned; both ≤ 1000. | **HOLDS** |
| HN3 | bf-505 (audit, fuel 10): `saltbuild EXIT=1`, **ONE error, at :19:72** (`decide` proved the proposition false), as ADDENDUM 1 placed it. | **HOLDS** |
| HN4 | 2 logs (bf-504, bf-505) against the bound 3. `git diff --name-only --diff-filter=MDR f6102a8^..HEAD` lists 0 files of any kind. | **HOLDS** |

**4 of 4 HOLD.** The plain count's stop index (108) is a new measurement: X86MainEv's `okK` took fuel 109, one past it.

## Row 735 WHOLE: the hardened c-ares count through x86, end to end
| stage | object | results | logs |
|---|---|---|---|
| 0a+0b | TL_cares_count_mcvj, CaresCountCvjProbe, GreenCaresCountCvJ (`cares_count_cvj_value`) | KJ-0, 7/7 | bf-493..495 (495 a diagnostic) |
| 1+2 | TypedKj, StaticsKj, EnvKj, TransferKj (`kj_typedB`, `kj_value_typed`) | KJ-1, 5/5 | bf-496..497 |
| 3 | SrcKj, SrcTypedKj (`cares_count_cvj_srcInRange`) | KJ-2, 4/4 | bf-498..499 |
| 4a | X86Kj (`cares_count_x86j_value`) | KJ-3, 3/3 | bf-500..501 |
| 4b | X86WitKj (`cares_count_x86j_closedK`, GROUNDED) | KJ-4, 4/4 | bf-502..503 |
| 4c | X86MainKj (`cares_count_x86j_mainK`) | KJ-5, 4/4 | bf-504..505 |

- **27 of 27 predictions HOLD; 13 logs** (12 pinned, 1 diagnostic), against PRICE-HARDENED-COUNT's step 2 band of 10–16. Every
  object was GREEN at its first build; every pinned red fired at its placed sites (8 sites, 8 errors).
- **The claim at every stage is the plain one plus `hbyte`** (stage 3: plus nothing). The new proof text in the whole chain is the
  five byte facts of stage 0b (the price's named risk, one line each); everything else is renames, the steppers of row 736
  (`vrunVJ`, `vrunRSNJ`), `hbyte` passed along, and generated witness/main files. Each derivation is a committed tool whose every
  rename prints the tokens it touches and whose every edit asserts its anchor count.
- **The price was wrong once:** it said seven poison statements; there are five (PRICE-HARDENED-COUNT ADDENDUM 1). The diagnostic
  bf-495 measured the address forms the stepper meets (`fn name` at offset 0; `name + (z + -1)` at offset −1, not `z − 1`).
- One program (c-ares 1.11.0's count), one input for the witness ("a"). The writers (33 blocks each, PRICE-HARDENED-COUNT step 3)
  and the hardened versions composition are not done.
