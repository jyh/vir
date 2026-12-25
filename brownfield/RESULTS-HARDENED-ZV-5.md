# RESULTS — STATUS-vir row 734 stage 4c, and row 734 WHOLE: the hardened size function on its MAIN side (pinned 6498fe8)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (6498fe8, with stage 4b's results); X86MainZj
committed before its build; bf-488 (queued on the lock past a 600 s call, then green); the red and ADDENDUM 1 (committed while
bf-488 waited); bf-489.

**At the name "a", the hardened compiled size function returns 3 as a word**: `cares_size_x86j_mainZ` (no hypothesis, no resource
disjunct; its type inferred from the closed witness). The word run stops at step **39**, against the plain run's 33: six more word
steps over a run that reads two bytes (the per-statement split, 3 + 3, is an inference, not measured).

| id | measured | verdict |
|---|---|---|
| HM1 | bf-488: `saltbuild EXIT=0` at the first build, 0 errors, 0 `sorry`; `#check` (:28) prints `∃ mm ws m', S3.R3 CZj PZj layZ (.done ws, m') … ∧ VIRC.B.VRel … (bits w64 (BitVec.ofInt 64 (1 + 2))) ws`: 0 `∨`, 0 `ResWhy`; `okZj` and `cares_size_x86j_mainZ` on the three axioms. | **HOLDS** |
| HM2 | `#eval` (:26): `some 39`, greater than 33 and at most 1000. | **HOLDS** |
| HM3 | bf-489 (audit, fuel 10): `saltbuild EXIT=1`, **ONE error at :17:71**, the site derived by the addendum's own command. | **HOLDS** |
| HM4 | 2 logs against the bound 3. `git diff --name-only --diff-filter=MDR 6498fe8^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**4 of 4 HOLD.**

## Row 734 WHOLE: the plain chain's six stages and its witness and main side, for the hardened term
| stage | pin → results | logs | new proof text |
|---|---|---|---|
| 0a + 0b term, value | e07006b → bceb54e | 4 | `letIteT_rule` + one refine (the byte facts) |
| 1 + 2 typed, statics, transfer | 692177f → 9c06287 | 2 | none |
| 3 in range | b08162a → a71ef91 | 5 | generic SrcRJ.lean; one step; NO cell premise |
| 4a x86 | 27a86ec → 5246102 | 2 | none |
| 4b closed witness | 86ba3fb → RESULTS-HARDENED-ZV-4 | 2 | `hbyteZ` (two decides) |
| 4c main side | 6498fe8 → this file | 2 | none (WRunOk reused) |
| **total** | | **17** | the plain chain's 19 (with its 3 extra probes) |

The hardened theorem differs from the plain one by ONE premise (every cell of the name's region a byte), and holds on its main
side at a real input. The plain chain's reds and costs carried over; the new generic lemmas (`letIteT_rule`, SrcRJ, WRunOk) serve
any later program translated with `--poison-join`. Row 733 (flip T's defaults to the hardened mode) is now worth taking.
