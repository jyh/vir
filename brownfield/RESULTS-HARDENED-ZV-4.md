# RESULTS — STATUS-vir row 734 stage 4b: a CLOSED witness of the hardened `cares_size_x86j_value` (pinned 86ba3fb)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (86ba3fb); X86WitZj generated from X86WitZv's
W4 and W6 under token-boundary renames, committed before its build; bf-486 (green); ADDENDUM 1 and the red; bf-487; the hardened
list and the census at e90b228.

**The hardened x86 theorem is NOT VACUOUS.** `cares_size_x86j_closedZ` (no hypothesis) applies `cares_size_x86j_value` at the name
"a" with every premise discharged by a closed term, the byte premise included (`hbyteZ`: the name's two cells, 97 and 0). It
reuses row 725's store, layout, CPU and driver call unchanged: the hardened program's stub head has the plain one's size, so
`layZ.stubRet` (a layout FIELD, the risk the pin named) still holds.

| id | measured | verdict |
|---|---|---|
| HW1 | bf-486: `saltbuild EXIT=0` at the FIRST build, 0 errors, 0 `sorry`; `#check @cares_size_x86j_closedZ` prints `∃ mm, …` with no hypothesis; `hbyteZ` on [propext, Quot.sound], `cares_size_x86j_runZ` and `cares_size_x86j_closedZ` on the three. `stubZj` held. | **HOLDS** |
| HW2 | `harness/headline_apps.py --sha e90b228 --list HEADLINES-BROWNFIELD-X86-HARDENED.tsv`: `cares_size_x86j_value` **GROUNDED**; UNGROUNDED 0, OPEN 0 (logs/ground-brownfield-x86-hardened-e90b228.out). | **HOLDS** |
| HW3 | bf-487 (audit, `hbyteZ` keeps j = 0 only): `saltbuild EXIT=1`, **ONE error at :16:24** (`omega could not prove the goal`), the site read from the file by the addendum's own command. | **HOLDS** |
| HW4 | 2 logs (bf-486, 487) against the bound 4. `git diff --name-only --diff-filter=MDR 86ba3fb^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**4 of 4 HOLD.**

## Row 734 so far
Stages 0a–4b in 15 logs (bf-473..487). The hardened size function is proved through x86 and witnessed at a real input. Left:
4c, the MAIN side at "a" (row 728's method: the word run of the hardened table, its stop index re-measured, `okRun`).
